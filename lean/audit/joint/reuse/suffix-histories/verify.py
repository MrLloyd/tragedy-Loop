"""复核留存摘要的完整性、顺序、逐批工作量和计数。"""
import json
import re
from compare import HERE, paths, check, workloads, sha

src = (HERE/"results.jsonl").read_bytes().replace(b"\r\n",b"\n")
check(sha(src) == "604cebf4dc3de9d8c3250984b0102461720285749cecccc22af7ef44f03eeb91", "结果版本")
rows = list(map(json.loads, src.splitlines()))
paths.provenance()
for row, (key, requests, ref) in zip(rows, workloads(), strict=True):
    check(row["id"] == key and row["common"] == len(ref) and row["requests"] == len(requests), key)
    check(re.fullmatch("[0-9a-f]{64}",row["digest"]) and row["size"]>0, key)
    check(row["pending"] == max(0,row["fed"]-3) and row["consumed"]>=min(3,row["fed"])
          and row["histories"] >= row["keys"], key)
total = {k:sum(row[k] for row in rows) for k in
         "common requests size histories events keys fed consumed pending".split()}
check(len(rows)==36 and total == dict(common=3239,requests=3419,size=1458514377,
      histories=412,events=13084,keys=84,fed=168,consumed=84,pending=104), "汇总")
print("样本",len(rows),"再次提交有旧项",sum(bool(r["fed"]) for r in rows),
      "仍有旧项",sum(bool(r["pending"]) for r in rows),total)
