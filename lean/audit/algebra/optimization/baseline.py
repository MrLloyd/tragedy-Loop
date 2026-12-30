"""在项目的 lean 目录运行。复现交接时的单进程测量，所有耗时单位为毫秒。
第一组取后 11 次中位数，第二组打印路径数、[补步入口数, 自动边数] 和两种总耗时，
最后一组打印标签数、整域和分页总耗时。仅作基准，不能替代等价证明。
"""
import subprocess,json,statistics,time,hashlib,pathlib,platform
exe=pathlib.Path('.lake/build/bin/forward.exe')
print(platform.platform(),platform.python_version(),hashlib.sha256(exe.read_bytes()).hexdigest())
cases=json.loads(pathlib.Path('audit/isolated.json').read_bytes())['cases']
p=subprocess.Popen([exe],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
def ask(op,**args):
    x=json.dumps(dict(op=op,**args),ensure_ascii=False).encode()+b'\n'
    start=time.perf_counter_ns()
    p.stdin.write(x)
    p.stdin.flush()
    out=p.stdout.readline()
    ms=(time.perf_counter_ns()-start)/1e6
    return ms,json.loads(out)['ok']
i=ask("initialize",config=cases[0]['config'])[1]['id']
print("start",ask('enabled',id=i)[1]['mode'])
for op,kw in [('replay',dict(labels=[])),('page',dict(offset=0,size=0)),('expand',dict(labels=[]))]:
    times=[ask(op,id=i,**kw)[0] for j in range(12)]
    print(op,statistics.median(times[1:]),flush=True)
expand=[]; replay=[]; totals=[0,0]
for c in cases:
    i=ask('initialize',config=c['config'])[1]['id']
    t,r=ask("expand",id=i,labels=c["inputs"])
    u,s=ask("replay",id=i,labels=r["labels"])
    assert s['entry']==r['result']['entry']
    totals[0]+=len(c["inputs"])+1
    totals[1]+=len(r['labels'])-len(c['inputs'])
    expand.append(t); replay.append(u)
print(len(cases),totals,sum(expand),sum(replay),flush=True)
i=ask("initialize",config=json.loads(pathlib.Path("tests/configs.json").read_bytes())[0])[1]['id']
while True:
    item=ask("successors",id=i,offset=0,size=1)[1][0]
    i=item['id']
    if item["entry"]["after"]["phase"]=="2":break
t,full=ask("enabled",id=i)
pages=[]; ms=0
for j in range(0,len(full['labels']),2048):
    tm,part=ask("page",id=i,offset=j,size=2048)
    pages.extend(part);ms+=tm
assert pages==full['labels']
print(len(pages),t,ms)
p.stdin.close()
assert p.wait()==0
