"""两套程序各自从合法制作起步。只共享公开约定和手选策略，不导入中间盘。"""
import hashlib,json,subprocess,sys,time
from pathlib import Path

class Game:
    def __init__(self,name,cfg):
        self.name=name
        exe=Path(".lake/build/bin",name+".exe")
        self.proc=subprocess.Popen([exe],stdin=subprocess.PIPE,stdout=subprocess.PIPE,encoding="utf8")
        self.id=self.ask("initialize",config=cfg)["id"]
        self.trace=[]
    def ask(self,op,**kw):
        body={"op":op,**kw}
        if hasattr(self,"id"): body.setdefault("id",self.id)
        self.proc.stdin.write(json.dumps(body,ensure_ascii=False)+"\n")
        self.proc.stdin.flush()
        out=self.proc.stdout.readline()
        if not out: raise RuntimeError((self.name,self.proc.poll()))
        ans=json.loads(out)
        if "error" in ans: raise ValueError((self.name,op,getattr(self,"id",None),ans["error"]))
        return ans["ok"]
    def play(self):
        page=self.ask("page",offset=0,size=1)
        if not page: return None,None
        l=page[0]
        if isinstance(l,dict) and "pick" in l:
            a=l["pick"]["arg"]
            if "play" in a and l["pick"]["group"]!=["J"]:
                a["play"]["cards"]=[["禁止密谋",1]]
        r=self.ask("step",label=l)
        self.id=r["id"]
        self.trace.append(l)
        return l,r["entry"]
    def close(self):
        self.proc.stdin.close()
        assert self.proc.wait()==0

def main():
    start=time.monotonic()
    config=json.loads(Path("tests/configs.json").read_bytes())[0]
    config["days"]=2
    old=Game("forward",config)
    new=Game("algebra",config)
    first=[]
    try:
        for i in range(200):
            u,a=old.play()
            v,b=new.play()
            if u!=v: raise AssertionError((i,u,v))
            if u is None: break
            assert b["label"]==v
            for k in ("phase","loop","day"):
                if a["after"][k]!=b["after"][k]:first.append((i,k,a["after"][k],b["after"][k]))
            if a["messages"]!=b["messages"]:first.append((i,a["messages"],b["messages"]))
            if i%10==0 or (first and first[0][0]==i):
                print(i,b["after"]["pc"],round(time.monotonic()-start,2),first[:1],flush=True)
            if "--trace" in sys.argv: print(i,v,b["after"]["pc"],b["messages"],flush=True)
            if "--short" in sys.argv and i==70: break
        else: raise AssertionError("测试未在预定轨迹内到达终局")
        assert len([x for x in new.trace if "禁止密谋" in str(x) and "'J'" not in str(x)])>=6
        print("步数",len(new.trace),"差异",len(first),first[:2],flush=True)
        assert not first
        for s in ["J","0","1","2"]:
            assert old.ask("observe",seat=s)==new.ask("observe",seat=s),s
        assert old.ask("outcome")==new.ask("outcome")
        print("FS 两日，四席初见、消息、状态轮日和结果一致",new.ask("outcome"),flush=True)
        if "--replay" in sys.argv:
            r=new.ask("replay",id=0,labels=new.trace)
            assert new.ask("state",id=r["id"])==new.ask("state")
            fill=new.ask("expand",id=0,labels=[l for l in new.trace if l!="auto"])
            assert fill["labels"]==new.trace
            assert new.ask("state",id=fill["result"]["id"])==new.ask("state")
            print("重放、补步、全历史一致",flush=True)
    finally:
        old.close()
        new.close()
if __name__=="__main__":main()
