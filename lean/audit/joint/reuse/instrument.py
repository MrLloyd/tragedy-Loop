"""只替换已锁定的原调用，构建退出即恢复源文件。"""
import hashlib, json, os, subprocess, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
BIN = ROOT / ".lake/build/bin/protagonist.exe"
LOCK = json.loads((HERE/"lock.json").read_bytes())


def sha(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def verify():
    for name, digest in LOCK.items():
        if sha(ROOT/name) != digest:
            raise RuntimeError(name)


def patch(name, s):
    def replace(old, new, count=1):
        nonlocal s
        if s.count(old) != count:
            raise ValueError((name,old,s.count(old)))
        s = s.replace(old,new)

    def wrap(expr, op, key='pure "0"', count=1):
        replace(expr, f'(timed "{op}" ({key}) (fun _ => {expr}))',count)

    if name == 'Input':
        replace('structure Header where', (HERE/'hooks.txt').read_text(encoding='utf8')+'\nstructure Header where')
    if name == 'Propagation':
        replace('\n  propagate rs b\n','\n  timed "propagate" (pure "0") (fun _ => propagate rs b)\n')
        wrap('inference q','inference')
    if name == 'Search':
        wrap('Casting.parse j','casting')
        wrap('Flow.beginGame Round.program Round.extra j','beginGame')
        wrap('q.agrees j s','agrees','positionKey s')
        wrap('choicesWith opts.sources h s n','choices','positionKey s')
    if name in ('Search','History'):
        wrap('execute Round.program s n l','execute','edgeKey s n l')
        wrap('normalize Round.program s','normalize','positionKey s')
        wrap('fits h s','fits','positionKey s')
        wrap('exactView h s','exact','positionKey s')
        wrap('nextRows '+('opts' if name=='Search' else '{}')+' h s n','nextRows','positionKey s')
    if name == 'History':
        wrap('n.labels','labels','positionKey s')
    if name == 'Schedule':
        wrap('prepare seed','prepare')
        wrap('Support.gainsOf q','gains')
        wrap('Support.restrictSlots q','restrict')
        wrap('makePlan q','plan')
        guard = '(do let rs := Make.delayed p.seed; return toString r ++ "." ++ toString rs.length ++ "." ++ toString (rs.all fun x => !(x.board.map Prod.fst).contains "仙人"))'
        wrap('assemble p.seed p.plans r p.allowed','family',guard)
        wrap('Json.parse w','parse','wordKey w',2)
        wrap('begin? q j','begin','wordKey w',2)
        wrap('search {} q.target s (q.budget 0)','search','positionKey s')
        wrap('forest fast q.target s depth','forest','(do return (← positionKey s) ++ "." ++ toString fast ++ "." ++ toString depth)')
        wrap('forest true q.target x.state (q.budget 0)','forest','(do return (← positionKey x.state) ++ ".true." ++ toString (q.budget 0))')
        wrap('s.initial.get (s.turn / 3)','get','pure ("0." ++ toString (s.turn / 3))')
        wrap('f.get a.page','get','pure (toString a.cap ++ "." ++ toString a.page)')
        wrap('continueAt s.plan.q x','A','wordKey x.writing')
        wrap('s.page','page','pure (toString s.turn)')
    if name == 'Protocol':
        wrap('intake j','intake')
        wrap('versioned old j','version',count=2)
        wrap('request old line','request')
        wrap('reply.compress','encode')
    return s


def build():
    subprocess.run(['lake','-f','protagonist.toml','build','protagonist'],cwd=ROOT,
                   env=dict(os.environ,TEMP=str(HERE),TMP=str(HERE)),check=True)


def instrument():
    verify()
    originals = {}
    try:
        for name in ['Input','Propagation','Search','History','Schedule','Protocol']:
            path = ROOT/'Protagonist'/(name+'.lean')
            data = path.read_bytes()
            result = patch(name,data.decode().replace('\r\n','\n'))
            originals[path] = data
            path.write_bytes(result.encode())
        build()
    finally:
        for path,data in originals.items():
            path.write_bytes(data)
        verify()

