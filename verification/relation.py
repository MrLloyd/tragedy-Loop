"""检查有限代入中的一步纤维和无输入环。"""


def verify_edges(domain, edges, final=False):
    legal = set(domain)
    if final != (not legal):
        raise ValueError("终局或空域")
    if len({label.kind for label in legal}) > 1:
        raise ValueError("模式不互斥")
    found = {}
    for label, state, messages in edges:
        result = state, messages
        if label in found and found[label] != result:
            raise ValueError("同一标签多个结果")
        found[label] = result
    if found.keys() != legal:
        raise ValueError("多边或缺边")


def verify_progress(edges):
    """输入顶点为带前提的有限控制点，忽略等待外部输入的边。"""
    auto = {u: v for u, label, v in edges if label.kind == "τ"}
    finished = set()
    for u in auto:
        path = set()
        while u in auto and u not in finished:
            if u in path:
                raise ValueError("纯自动环")
            path.add(u)
            u = auto[u]
        finished.update(path)
