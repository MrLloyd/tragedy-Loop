"""单机测试台。一个启动器只在本机创建一桌，令牌经链接片段交给浏览器。"""
import argparse
import json
import secrets
import webbrowser
from http.server import ThreadingHTTPServer
from threading import Lock

from .adapter import Session
from .room import Handler as PageHandler, ROOT


def html():
    template = (ROOT / "index.html").read_text("utf8")
    return template.replace("/*editor*/", (ROOT / "editor.js").read_text("utf8")).encode()


class Handler(PageHandler):
    def local(self):
        origin = self.server.origin
        return (self.headers.get_all("Host") == [origin.removeprefix("http://")]
                and self.headers.get_all("Origin", [origin]) == [origin])

    def do_GET(self):
        if not self.local():
            return self.reply(403, b"{}")
        super().do_GET()

    def do_POST(self):
        auth = self.headers.get("Authorization", "")
        if (self.path != "/solo" or not self.local() or not auth.isascii()
                or not secrets.compare_digest(auth, "Bearer " + self.server.token)):
            return self.reply(403, b"{}")
        try:
            length = int(self.headers["Content-Length"])
            if not 0 < length <= 131072 or "Transfer-Encoding" in self.headers:
                raise ValueError
            req = json.loads(self.rfile.read(length))
            if not isinstance(req, dict) or not isinstance(req.get("op"), str):
                raise ValueError
        except (TypeError, ValueError, RecursionError):
            return self.reply(400, b'{"error":"Invalid JSON request"}')
        with self.server.lock:
            try:
                result = self.server.session.handle(req)
            except (ValueError, RuntimeError) as exc:
                result = {"error": str(exc) or "输入无效"}
            except Exception:
                result = {"error": "操作失败，请检查输入及本机引擎文件。"}
        self.reply(200, json.dumps(result, ensure_ascii=False).encode())


class Server(ThreadingHTTPServer):
    def __init__(self):
        self.page = html()
        self.lock = Lock()
        self.session = Session()
        self.token = secrets.token_urlsafe(32)
        super().__init__(("127.0.0.1", 0), Handler)
        self.origin = f"http://127.0.0.1:{self.server_port}"

    def server_close(self):
        super().server_close()
        with self.lock:
            self.session.close()


def main():
    parser = argparse.ArgumentParser(description="惨剧轮回 · 单机测试台")
    parser.add_argument("--no-browser", action="store_true", help="仅打印链接，不自动打开浏览器")
    args = parser.parse_args()
    with Server() as server:
        link = f"{server.origin}/#{server.token}"
        print("单机测试台 · 请保留此窗口，按 Ctrl+C 结束对局。请勿分享本机链接。")
        print(link, flush=True)
        if not args.no_browser and not webbrowser.open(link):
            print("未能自动打开浏览器，请在本机浏览器中打开上面的完整链接。")
        try:
            server.serve_forever()
        except KeyboardInterrupt:
            pass


if __name__ == "__main__":
    main()
