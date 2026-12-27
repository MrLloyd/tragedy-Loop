"""条目对象和调用者的静态交叉核验。执行见证另行记录。"""
from pathlib import Path
import json

def verify_instances(root, bindings, reached):
    source={}
    data={}
    for line in (root/"requirements.tsv").read_text("utf8").splitlines():
        k,t,_,v,*_=line.split("\t")
        if t=="常量":data[k]=json.loads(v)
        if t in {"引用","计算","常量字段"}:source[k]=(t,v)
    result={}
    inverse={}
    for row in (root/"instances.tsv").read_text("utf8").splitlines():
        k,obj,selector,path=row.split("\t")
        owner,field=k.split("/",1)
        assert owner in data and bindings[owner][0]==obj and obj in reached,k
        assert k in source and k not in result and k not in bindings and selector==field,k
        t,v=source[k]
        call=path.split()
        assert call and all(n in reached for n in call),k
        if t=="引用":
            chain=v.split(" → ")
            assert field=="引式" and owner==chain[0] and len(chain)==len(set(chain)),k
            assert call==[bindings[key][0] for key in chain[1:]],k
        elif owner.startswith("K.") and field.startswith("能力"):
            assert 1<=int(field[-1])<=len(data[owner][-1].split("、")),k
            assert "Forward.parameters" in call and "Forward.friendlyPart" in call,k
        elif ".E" in owner:
            assert {"Forward.eventPart","Forward.Config.correctDay","Forward.targets"} & set(call),k
        assert (obj,selector) not in inverse,k
        inverse[obj,selector]=k
        result[k]=(obj,field,call)
    assert not {k for k,(t,_) in source.items() if t=="引用"}-result.keys()
    return result
