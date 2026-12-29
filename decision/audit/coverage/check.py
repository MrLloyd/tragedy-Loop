import sys,json,subprocess,hashlib
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import replay as r
from copy import deepcopy

def ll(hope):
    c=deepcopy(r.cases[16]['config'])
    c['y']='LL.R5'
    c['roster'][1]['role']['front']='关键人物'
    c['roster'].append(dict(name='巫女',origin='神社',sources=[],role=dict(front='杀手',back=None)))
    m=deepcopy(r.cases[16]['inputs'][:9])
    m[5]['pick']['arg']['play']['targets']=['职员']
    if hope:
        m[5]['pick']['arg']['play']=dict(cards=[['希望+1',1]],targets=['职员'])
    return c,m

def q(op,id=0,**kw):
    print(json.dumps(dict(op=op,id=id,**kw)),file=p.stdin,flush=True)
    a=json.loads(p.stdout.readline())
    if 'ok' not in a: raise ValueError(str(a)[:400])
    return a['ok']

def cases():
    for n in range(1,16,2):
        row=r.cases[n]
        yield row['config']['m'],dict(row['config'],talk=1),row['inputs'],r.H
    c,m=r.fs([2,1])
    c['roster'].append(dict(name='手下',origin=None,sources=[],role=dict(front='平民',back=None)))
    for i,z in [(11,'学校'),(1,'医院')]:
        m.insert(i,dict(pick=dict(group=['J'],arg=dict(area=dict(z=z)))))
    yield '手下',c,m,r.H
    c,m=r.fs([1])
    c['roster'].append(dict(name='学者',origin='医院',sources=[],role=dict(front='平民',back=None)))
    m.insert(2,dict(pick=dict(group=['J'],arg=dict(choice=dict(name='轮初强制',args=['友'])))))
    for a,b in zip(m[5:8],['学者','医生','男学生'],strict=True):
        a['pick']['arg']['play']=dict(cards=[['友好+2',1]],targets=[b])
    for args in [['医生','1','医院','','学者','1'],['男学生','1','学校','','女学生'],['学者','1','医院','']]:
        m.insert(-2,dict(pick=dict(group=['0'],arg=dict(choice=dict(name='友好',args=args)))))
    yield '学者',c,m,r.H
    for hope in (False,True):
        c,m=ll(hope)
        team=r.H if hope else r.H[:2]
        if not hope:
            m.append(r.cases[16]['inputs'][9])
        for a in c['roster']:
            m.append(dict(pick=dict(group=team,arg=dict(answer=dict(key=[a['name'],'单'],role=a['role']['front'])))))
        yield '抑制' if hope else '未抑制',c,m,team
        if hope:
            dead,turns=deepcopy((c,m))
            dead['roster'][1].update(name='护士',origin='医院')
            turns[5]['pick']['arg']['play']['targets']=['护士']
            turns[10]['pick']['arg']['answer']['key'][0]='护士'
            yield '死卡抑制',dead,turns,team
    for seat in ('1','2'):
        c,m=ll(True)
        c['calendar'][0].update(event='LL.E2',title='代行者')
        for who,target in [('J',seat),(seat,'医生')]:
            m.append(dict(pick=dict(group=[who],arg=dict(choice=dict(name='事件参数',args=[who,target,';'])))))
        m.append(m[2])
        yield '代行'+seat,c,m,r.H

def audit(name,c,m,win):
    global cut
    cut='制作'
    start=q('initialize',config=c)['id']
    if name=='抑制':
        try:
            q('initialize',config=dict(c,talk=1))
        except ValueError as err:
            assert '冲突 F9' in str(err)
        else:
            raise AssertionError('LL 错放商议开关')
    run=q('expand',start,labels=m)
    end=run['result']['id']
    labels=run['labels']
    assert [x for x in labels if x!='auto']==m
    init={s:q('observe',start,seat=s)['initial'] for s in r.seats}
    assert all(init[s]==dict(init['J'],secret=None) for s in r.H)
    assert init['J']['secret']['roster']==c['roster']
    views={s:[] for s in r.seats}
    groups,public,trace=[],[],[]
    now=start
    history=[]
    for cut,label in enumerate(labels+[None]):
        if label!='auto':
            menu=q('domain',now)
            for s in r.seats:
                expected=dict(initial=init[s],messages=views[s])
                assert q('observe',now,seat=s)==expected==q('observe',end,seat=s,length=cut),s
            joint=q('observeGrouped',end,audience='joint',authorized=True,length=cut)
            assert joint['choiceGroups']==groups
            assert joint['views']==[dict(initial=init[s],messages=views[s]) for s in r.H]
            if label is None:
                assert menu==dict(mode='终局',labels=[],group=[],discussion=[])
                assert q('outcome',now)==q('outcome',end)==win
                assert ['终局',win] in public
                break
            if 'pick' in label:
                who=label['pick']['group']
                arg=label['pick']['arg']
                kind=next(iter(arg))
                action=arg[kind].get('name',kind)
                assert menu['group']==who and menu['mode']=='选'
                talk=who if kind=='answer' else r.H if c['talk'] or kind in ('leader','vote') else []
                assert menu['discussion']==talk,(action,menu['discussion'])
                if kind=='answer':
                    assert ['资格',who] in public
                if kind=='area':
                    assert ['初区',[arg[kind]['z']]] not in views['J']
                if action=='推理':
                    assert not any(k=='资格' for k,_ in public)
                trace.append(f"{cut}{action}/{''.join(who)}/{''.join(talk) or '-'}")
            else:
                assert menu['mode']=='抽' and menu['discussion']==r.H
        step=q('step',now,label=label)
        now=step['id']
        if name=='学者' and cut in (37,44,51):
            assert step['entry']['messages'][0]==dict(kind='友好声明',audience=r.seats,args=arg['choice']['args'][:2]+arg['choice']['args'][4:5])
            assert step['entry']['messages'][1]==dict(kind='参数',audience=['0'],args=arg['choice']['args'][4:])
        if name=='手下' and cut in (2,57):
            assert step['entry']['messages'][-1]==dict(kind='初区',audience=['J'],args=[arg['area']['z']])
        count=[0]*3
        if name.startswith('代行') and cut in (40,44):
            assert step['entry']['messages']==[dict(kind='选择',audience=who,args=[name[-1] if cut==40 else '医生'])]
        for msg in step['entry']['messages']:
            a,k,v=map(msg.get,('audience','kind','args'))
            if set(a)==set(r.seats):
                public.append([k,v])
            if k in ('初区','轮末失败依据','发生依据','幕后效果','身份变化'):
                assert a==['J'],k
            if k in ('暗置','字母','手牌'):
                assert len(a)==1
            if k=='暗置':
                assert a==who
            for s in a:
                views[s].append([k,v])
                if k=='选择' and s in r.H:
                    count[int(s)]+=1
        if any(count):
            groups.append(count)
        if c['m']=='LL':
            history.append([public.copy()]+[views[s].copy() for s in r.seats])
    if name=='手下':
        assert [v for k,v in views['J'] if k=='初区']==[['医院'],['学校']]
    if name.startswith('代行'):
        assert ['无现象',['代行者']] in public
        assert groups==[[1,0,0],[int(s==name[-1]) for s in r.H]]
    elif c['m']=='LL':
        assert [v for k,v in public if k=='资格']==[win]
        assert [v for k,v in public if k=='C推理']==([] if name!='未抑制' else [['2','男学生']])
        if name=='死卡抑制':
            assert ['同时',['盘面','主人公死亡']] in public
            assert ['幕后效果',['护士/关键人物/失败']] in views['J']
            assert all(k!='失败' for k,_ in public)
            assert any(k=='盘面' and '护士' in v and '死' in v for k,v in public)
        assert ['主人公死亡',[]] in public
        assert all([v for k,v in views[s] if k=='字母']==([] if s=='J' else [['ABC'[int(s)]]]) for s in r.seats)
    print(name,cut,''.join(win),' '.join(trace),flush=True)
    return history

def first(a,b):
    assert a and b
    return [next((i for i,(u,v) in enumerate(zip(a,b),1) if u[j]!=v[j]),None) for j in range(5)]

if __name__=='__main__':
    if not __debug__: raise SystemExit('请启用断言')
    release=json.loads((r.root/'lean/audit/algebra/release.json').read_bytes())
    assert hashlib.sha256(r.exe.read_bytes()).hexdigest()==release['程序']['forward']==r.digest
    results={}
    for case in cases():
        with subprocess.Popen([r.exe],stdin=-1,stdout=-1,encoding='utf8') as p:
            try:
                results[case[0]]=audit(*case)
            except Exception:
                print('首差',case[0],cut)
                raise
    for a,b,expected in [('未抑制','抑制',[18,18,18,16,18]),('代行1','代行2',[None,41,None,45,45])]:
        diff=first(results[a],results[b])
        print(a,b,'首差 公共 J 0 1 2',diff)
        assert diff==expected



