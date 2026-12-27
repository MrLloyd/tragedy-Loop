"""从隔离输入转录。生成测试文件，程序不读取。"""
import json
from pathlib import Path
import sys
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root))
from verification.inputs import example, ROWS


def convert(raw):
    p,s=raw["pub"],raw["sec"]
    def casting(a):
        r=s["roles"].get(a)
        if isinstance(r,tuple):
            r=dict(front=r[0],back=r[1])
        elif r is not None:
            r=dict(front=r,back=None)
        return dict(name=a,role=r,origin=s["origins"][a],sources=s["sources"].get(a,[]))
    days=[dict(day=i,title=p["calendar"][i][0],note=p["calendar"][i][1],event=e,actor=a,secret=n)
          for i,(e,a,n) in s["events"].items()]
    return dict(p,calendar=days,title=s["title"],y=s["y"],x=s["x"],
                roster=[casting(a) for a in s["roster"]],extra=s["extras"])


if __name__=="__main__":
    fixtures=[convert(example(m,1)) for m in ROWS]
    Path(__file__).with_name("configs.json").write_text(json.dumps(fixtures,ensure_ascii=False,indent=2)+"\n","utf8")
