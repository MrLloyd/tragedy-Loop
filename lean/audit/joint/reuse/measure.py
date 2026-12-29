import os, json, time, subprocess, threading, gzip, platform, sys
from instrument import HERE, ROOT, BIN, sha, build, instrument, verify

OUT = HERE / "rerun"
clock = time.perf_counter
release = json.loads((HERE.parent/'release.json').read_bytes())


def ready():
    while subprocess.run(['powershell.exe','-NoProfile','-Command','@(Get-Process -Name protagonist -ErrorAction SilentlyContinue).Count'],
                          stdout=subprocess.PIPE,check=True).stdout.strip() != b'0':
        time.sleep(8)


def send(p,q):
    p.stdin.write((json.dumps(q,ensure_ascii=False)+'\n').encode())
    p.stdin.flush()
    return p.stdout.readline()


def control():
    a,b,*_ = map(json.loads,(HERE.parent/'history-example.jsonl').read_bytes().splitlines())
    b.pop('mode')
    return [[a]+[dict(op='more',version=1,work=1)]*13,[a,b]]


def run(queries,limit,tag):
    ready()
    lines, times = [], []
    with (OUT/'events.tmp').open('wb') as log, subprocess.Popen([BIN],stdin=-1,stdout=-1,stderr=log) as p:
        assert json.loads(send(p,{}))['status']=='invalid'
        start = clock()
        timer = threading.Timer(max(0,start+limit-clock()),p.kill)
        timer.start()
        try:
            while clock()-start < limit:
                i = len(lines)
                q = queries[i] if i<len(queries) else dict(op='more',version=1,work=1)
                try:
                    line = send(p,q)
                except BrokenPipeError:
                    line = b''
                elapsed = clock()-start
                if elapsed >= limit or not line:
                    if elapsed < limit-.01:
                        raise RuntimeError(tag)
                    break
                ans = json.loads(line)
                assert ans['status']=='partial'
                times.append(round(elapsed*1000,4))
                lines.append(line)
                if (limit==5 and ans['results']) or (limit!=5 and len(lines)==len(queries)):
                    break
        finally:
            timer.cancel()
            timer.join()
            if clock()-start >= limit and p.poll() is None:
                p.kill()
            p.stdin.close()
            p.wait()
        end = clock()-start
    raw = (OUT/'events.tmp').read_bytes()
    (OUT/'events.tmp').unlink()
    if raw:
        (OUT/(tag+'.gz')).write_bytes(gzip.compress(raw,mtime=0))
    hit = bool(lines and json.loads(lines[-1])['results'])
    return lines,dict(ms=times,exit_ms=round(end*1000-(times[-1] if hit else limit*1000),4),
                      hit=hit,boundary=json.loads(lines[0]).get('boundary') if lines else None)


def reference():
    verify()
    assert release['启用'] and sha(BIN)==release['protagonist.exe']
    results=[]
    for i,qs in enumerate(control()):
        lines,r=run(qs,100,'ref')
        assert len(lines)==len(qs) and json.loads(lines[0])['results']
        results.append(dict(lines=[x.decode() for x in lines],ms=r['ms']))
    (OUT/'reference.json').write_text(json.dumps(results,ensure_ascii=False),encoding='utf8')


def save(name,data):
    (OUT/name).write_text(json.dumps(data,ensure_ascii=False,indent=1),encoding='utf8')


def compare():
    refs=json.loads((OUT/'reference.json').read_bytes())
    records=[]
    for i,qs in enumerate(control()):
        tag='c'+str(i)
        lines,r=run(qs,120,tag)
        assert [x.decode() for x in lines]==refs[i]['lines']
        events=gzip.decompress((OUT/(tag+'.gz')).read_bytes()).decode().splitlines()
        pages=[int(x.split()[2]) for x in events if x.startswith('+ page ')]
        assert pages==(list(range(14)) if not i else [0])
        assert sum(x.startswith('+ A ') for x in events)==i
        records.append(dict(tag=tag,ms=r['ms'],equal=len(lines),original=refs[i]['ms']))
    save('control.json',records)


def batch():
    rows=[]
    for seed in [291217,291218]:
        for line in (HERE.parent/f'random-{seed}.jsonl').read_bytes().splitlines():
            x=json.loads(line)
            q=x['query']
            assert q['work']==1 and q['op']=='open'
            tag=f"{seed}-{x['number']:02}"
            _,r=run([q],5,tag)
            rows.append(dict(tag=tag,module=x['module'],phase=x['phase'],audience=q['audience'],**r))
            save('runs.json',rows)
            print(tag,r['hit'],len(r['ms']),flush=True)
    assert len(rows)==36


def collect():
    save('environment.json',dict(platform=platform.platform(),cpu=os.cpu_count(),python=platform.python_version(),cpu_model=platform.processor(),
         lean=subprocess.check_output(['lean','--version']).decode().strip(),
         binary=sha(BIN),original=release['protagonist.exe'],forward=release['正式正向'],
         lock=sha(HERE/'lock.json'),hooks=sha(HERE/'hooks.txt'),patch=sha(HERE/'instrument.py')))
    compare()
    batch()


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('复跑必须开启断言')
    OUT.mkdir()
    verify()
    build()
    reference()
    try:
        instrument()
        collect()
    finally:
        verify()
        build()
        assert sha(BIN)==release['protagonist.exe']

