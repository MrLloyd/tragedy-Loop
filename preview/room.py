"""单桌房间。由受信任的主持端运行，四个浏览器仅发送席位请求。"""
import argparse
import json
import ipaddress
import socket
import re
import secrets
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from threading import Lock
from pathlib import Path

from . import adapter as core

ROOT = Path(__file__).resolve().parents[1] / "test-ui"


def html():
    text = (ROOT / "index.html").read_text("utf8")
    for name in ("offline", "local", "boot"):
        text = re.sub(r"/\*" + name + r"-start\*/.*?/\*" + name + r"-end\*/", "", text, flags=re.S)
    text = text.replace("/*editor*/", (ROOT / "editor.js").read_text("utf8") + "\n" +
                        (ROOT / "room.js").read_text("utf8"))
    text = re.sub(r"<footer>.*?</footer>", "<footer><small>分席房间 · 请勿共享个人链接。关闭主持端后本局结束。</small></footer>", text)
    text = re.sub(r"<!--solo-->.*?<!--/solo-->", "", text, flags=re.S)
    return (text.replace("离线测试台", "分席房间").replace("当前席位的私信", "我的私信")
            .replace("正在启动离线规则引擎", "正在核对席位").replace("惨剧轮回 · 测试台", "惨剧轮回 · 分席房间")).encode()


class Room:
    def __init__(self):
        self.lock = Lock()
        self.session = core.Session(multiplayer=True)
        self.tokens = {secrets.token_urlsafe(32): seat for seat in ("J", 0, 1, 2)}
        self.version = secrets.token_urlsafe()
        self.catalog = core.catalog()
        self.start(self.catalog["modules"]["FS"]["sample"])

    def start(self, data):
        self.session.handle(dict(op="start", data=data))
        self.setup = secrets.token_urlsafe()
        self.data = data
        self.public = {k:data["pub"][k] for k in ("m","talk","seats","days","loops","special","d","calendar") if k in data["pub"]}
        self.version = secrets.token_urlsafe()

    def view(self, seat, page=0, skill=None):
        state = self.session.history[-1]
        view = state.panel(page, skill, viewer=seat)
        payload = dict(view=view, me=seat, data={"pub":self.public})
        if seat == "J":
            payload["data"] = self.data
            payload["setup"]=self.setup
        if seat in state.group:
            payload["version"] = self.version
        return payload

    def request(self, seat, req):
        # 只接受房间令牌确定的席位，拒绝单机切席字段。
        if "viewer" in req:
            raise PermissionError
        op = req["op"]
        if op == "catalog":
            if seat == "J":
                return self.catalog
            return {"modules":{m:{k:v for k,v in info.items() if k in ("roles","events","rules")}
                              for m, info in self.catalog["modules"].items()}}
        if op == "view":
            return self.view(seat)
        if op in ("slots", "draft") and seat == "J":
            return self.session.handle(req)
        if op == "start" and seat == "J" and req.get("setup")==self.setup:
            self.start(req["data"])
            return self.view(seat)
        if req.get("version") != self.version:
            return {"error":"当前输入已过期或不属于本席，请等待刷新"}
        s = self.session.history[-1]
        if seat not in s.group:
            raise PermissionError
        pc = s.pc
        if op == "page":
            page = req["page"]
            if type(page) is not int or not 0 <= page <= 10000:
                raise ValueError
            return self.view(seat, page, req.get("skill"))
        expected = {"放置":"cards", "C推理":"answer"}.get(pc,"pick")
        if op != expected:
            raise PermissionError
        if op == "pick" and (type(req["index"]) is not int or not 0 <= req["index"] < 180018):
            raise ValueError
        self.session.handle(req)
        self.version = secrets.token_urlsafe()
        return self.view(seat)


class Handler(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def reply(self, status, body, mime="application/json"):
        self.send_response(status)
        self.send_header("Content-Type", mime+"; charset=utf-8")
        self.send_header("Cache-Control", "no-store")
        self.send_header("Referrer-Policy", "no-referrer")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Content-Security-Policy", "default-src 'none'; style-src 'unsafe-inline'; script-src 'unsafe-inline'; connect-src 'self'; frame-ancestors 'none'; base-uri 'none'; form-action 'none'")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        if self.path != "/":
            return self.reply(404,b"{}")
        self.reply(200,self.server.page,"text/html")

    def do_POST(self):
        room = self.server.room
        auth = self.headers.get("Authorization","")
        if self.path != "/seat" or not auth.startswith("Bearer ") or auth[7:] not in room.tokens:
            return self.reply(403,b"{}")
        seat = room.tokens[auth[7:]]
        try:
            length = int(self.headers["Content-Length"])
            if not 0 < length <= 131072:
                raise ValueError
            req = json.loads(self.rfile.read(length))
            with room.lock:
                result = room.request(seat, req)
        except PermissionError:
            return self.reply(403,b"{}")
        except ValueError as exc:
            result = {"error":str(exc) if seat == "J" else "输入无效"}
        except Exception:
            result = {"error":"输入不合法，请检查选项、行动牌及目标"}
        self.reply(200,json.dumps(result,ensure_ascii=False).encode())


class Server(ThreadingHTTPServer):
    def server_close(self):
        super().server_close()
        if hasattr(self,"room"):
            with self.room.lock:
                self.room.session.close()


def create(host,port):
    server = Server((host,port),Handler)
    server.room = Room()
    server.page = html()
    return server


def choose_host():
    hosts = ["127.0.0.1"]
    for item in socket.getaddrinfo(socket.gethostname(), None, socket.AF_INET):
        ip = ipaddress.ip_address(item[4][0])
        if ip.is_private and not ip.is_loopback and not ip.is_link_local and str(ip) not in hosts:
            hosts.append(str(ip))
    print("惨剧轮回 · 分席房间")
    print("  1  仅此电脑（默认）")
    for i,host in enumerate(hosts[1:],2):
        print(f"  {i}  局域网 {host}")
    print("局域网使用明文 HTTP，仅用于可信私网。不要将端口开放到公网。")
    while True:
        n=input("请选择地址序号，回车使用本机模式  ").strip() or "1"
        if n.isdecimal() and 1<=int(n)<=len(hosts):
            return hosts[int(n)-1]


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--host", default="127.0.0.1")
    parser.add_argument("--port",type=int,default=0)
    parser.add_argument("--choose", action="store_true")
    args = parser.parse_args()
    if args.choose:
        args.host = choose_host()
    with create(args.host,args.port) as server:
        print("主持端 · 下列链接分别交给本人，勿共享整个窗口。按 Ctrl+C 关闭。")
        for token, seat in server.room.tokens.items():
            print(f"{core.seat(seat)}  http://{args.host}:{server.server_port}/#{token}",flush=True)
        try:
            server.serve_forever()
        except KeyboardInterrupt:
            pass