"""从逐调用事件重算。遇到未配对开始只记在途，不补造返回时间。"""
import csv, gzip, json, sys
from collections import Counter, defaultdict
from instrument import HERE, sha, verify

OUT = HERE/'rerun' if sys.argv[1:]==['--rerun'] else HERE
PURE = {'parse','casting','beginGame','normalize','execute','labels'}
TARGET = {'begin','agrees','fits','exact','choices','nextRows','search','forest','family','get'}
OPS = PURE | TARGET


def read(name):
    return json.loads((OUT/name).read_bytes())


def table(name, header, rows):
    with (OUT/name).open('w',encoding='utf8',newline='') as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n')
        w.writerow(header.split())
        w.writerows(rows)


def ms(n):
    return round(n/1e6,5)


def analyze(row, stats, pairs, families):
    tag=row['tag']
    stack=[]
    seen={}
    expired=set()
    guarded=set()
    plan=page=0
    source='准备'
    word=None
    turn='-'
    peak=(0,'-',0)
    totals=Counter()
    whole=0
    data=gzip.decompress((OUT/(tag+'.gz')).read_bytes())
    # 握手的 request 和 encode 均不计入。
    events=data.splitlines(keepends=True)
    assert [x.split()[1] for x in events[:4]]==[b'request']*2+[b'encode']*2
    for raw in events[4:]:
        if not raw.endswith(b'\n'):
            assert not row.get('hit',True)
            break
        sign,op,*args=raw.decode().split()
        if sign=='+':
            k,=args
            if op=='request':
                source,word,turn='准备',None,'-'
            if op=='plan':
                plan+=1
                for key,(src,_) in list(seen.items()):
                    if key[0] in TARGET:
                        stats[tag,src,key[0]]['失效']+=1
                        expired.add(key[::2])
                        del seen[key]
            if op in ('page','A'):
                page+=1
                turn=k if op=='page' else '旧'
                source='PFU'[int(k)%3] if op=='page' else 'A'
            if op in ('parse','A'):
                word=k
            if op in ('request','encode'):
                source='协议'
            if op=='plan' or op=='intake':
                source='准备'
            c=stats[tag,source,op]
            c['请求']+=1
            key=None
            if op in OPS:
                if op=='family':
                    cap,n,g=k.split('.')
                    eq=g=='true' and plan in guarded
                    families.append([tag,plan,turn,cap,n,g,int((op,plan,cap) in seen),int(eq)])
                    k=cap
                elif op=='get':
                    # initial 一次构造，正层每次重新构造，引用不跨次。
                    if not k.startswith('0.'):
                        k=(page,k)
                else:
                    assert word is not None
                    k=(word,k)
                key=(op,plan if op in TARGET else 0,k)
                c['展开']+=1
                if key in seen:
                    src,prev=seen[key]
                    c['重复']+=1
                    c['跨页']+=prev!=page
                    pairs[tag,src,source,op]+=1
                elif key[::2] in expired:
                    c['换版同参']+=1
            stack.append([op,c,key,source,turn,0,args[0]])
        else:
            name,c,key,src,t,child,k=stack.pop()
            assert name==op and sign=='-'
            b,e=map(int,args)
            dur=e-b
            assert dur>=child
            if stack:
                stack[-1][5]+=dur
            else:
                whole+=dur
            c['返回']+=1
            c['含']+=dur
            c['净']+=dur-child
            totals[op]+=dur-child
            peak=max(peak,(dur-child,f'{src}/{t}/{op}',page))
            if key:
                seen.setdefault(key,(src,page))
            if op=='family' and k.endswith('.true'):
                guarded.add(plan)
    if row.get('hit',True):
        assert not stack
    hotspot=totals.most_common(1)[0]
    end=row['ms'][-1] if row.get('hit',True) else 5000
    return [tag,row.get('module','FS'),row.get('audience','joint'),row.get('phase','对照'),
            len(row['ms']),round(end,3),'对照' if tag.startswith('c') else
            ('≤1秒' if end<=1000 else '≤5秒') if row['hit'] else '中止',
            row.get('exit_ms','-'),peak[1],ms(peak[0]),hotspot[0],ms(hotspot[1]),
            '/'.join(f'{x[3]}:{x[4]}:{x[0]}' for x in stack) or '-',
            round(end-ms(whole),3),sha(OUT/(tag+'.gz'))]


def main():
    verify()
    env=read('environment.json')
    for path,key in [('lock.json','lock'),('instrument.py','patch'),('hooks.txt','hooks')]:
        assert sha(HERE/path)==env[key]
    stats=defaultdict(Counter)
    pairs=Counter()
    families=[]
    rows=read('control.json')+read('runs.json')
    assert [r['tag'] for r in rows]==['c0','c1']+[f'{s}-{i:02}' for s in (291217,291218) for i in range(1,19)]
    assert [r['equal'] for r in rows[:2]]==[14,2]
    results=[analyze(row,stats,pairs,families) for row in rows]
    assert [(x[2],x[3],x[6]) for x in families if x[0]=='c0']==[('-','0',0),('4','1',0),('10','2',0),('13','1',1)]
    assert stats['c0','F','beginGame']['重复']==5
    assert stats['c0','F','execute']['跨页']==44
    assert stats['c1','A','execute']['请求']>0
    assert sum(pairs.values())==sum(c['重复'] for c in stats.values())
    table('cases.tsv','编号 模组 授权 阶段 完整回复 毫秒 档 退出毫秒 最慢净调用 毫秒 累计净热点 毫秒 在途栈 外围及未闭合毫秒 日志SHA256',results)
    table('family.tsv','编号 计划 turn cap 名单数 全无仙人 精确重复 守卫等价重复',families)
    table('pairs.tsv','编号 首源 再源 操作 重复', [(*k,v) for k,v in sorted(pairs.items())])
    agg=defaultdict(Counter)
    for (tag,src,op),c in stats.items():
        agg['对照' if tag.startswith('c') else '批次',src,op].update(c)
    for file,entries in [('detail',stats),('total',agg)]:
        def values():
            for (tag,src,op),c in sorted(entries.items()):
                n=c['展开']
                r=c['重复']
                counts=[n,n-r,r,c['跨页'],round(r/n,6) if n else '-',c['失效'],c['换版同参'],0]
                yield [tag,src,op,c['请求'],c['返回'],*(counts if op in OPS else ['-']*8),
                       ms(c['含']),ms(c['净'])]
        table(file+'.tsv','组 来源 操作 请求 返回 展开 首展 重复 跨页 重复率 失效 换版同参 复用 含子毫秒 净毫秒',values())
    summary=[]
    for group in ('对照','批次'):
        for source in 'PFUA':
            for op in ('parse','beginGame','execute','family'):
                c=agg[group,source,op]
                n=c['展开']
                summary.append([group,source,op,n,c['返回'],c['重复'],c['跨页'],
                                round(c['重复']/n,6) if n else '-',ms(c['含'])])
    table('sources.tsv','组 来源 操作 请求及展开 返回 重复 跨页 重复率 含子毫秒',summary)
    print(len(rows),Counter(x[6] for x in results))


if __name__=='__main__':
    main()
