"""可信端回归。原始步号、标签和逐席回查数据只用于验收。"""
import hashlib
import json
import subprocess
from copy import deepcopy
from pathlib import Path

root = Path(__file__).resolve().parents[2]
exe = root / 'lean/.lake/build/bin/forward.exe'
digest = '931c8fd1c8f11c7343ee024d41d5c6e35feb13c9b4d17411b91776fe335bf5fe'
H = ['0', '1', '2']
seats = ['J', *H]
cases = json.loads((root / 'lean/audit/isolated.json').read_bytes())['cases']
sample = (root / 'lean/tests/FS.jsonl').read_text(encoding='utf8').splitlines()


def fs(values, duel=1, face='横向移动'):
    config = json.loads(sample[0])['config']
    config.update(y='FS.R2', d=duel)
    for card, role in zip(config['roster'], ['关键人物', '邪教徒', '传谣人', '亲友'], strict=True):
        card['role']['front'] = role
    base = cases[0]['inputs']
    labels = base[:1]
    for i, value in enumerate(values):
        turn = deepcopy(base[1+8*i:9+8*i])
        play = turn[1]['pick']['arg']['play']
        play['targets'][1] = '学校'
        play['cards'][1][0] = f'密谋+{value}'
        turn[2]['pick']['arg']['play'] = dict(cards=[[face, 1]], targets=['医院'])
        if duel:
            labels.append(dict(pick=dict(group=H, arg=dict(vote=dict(giveUp=False)))))
        turn.insert(5, dict(pick=dict(group=['J'], arg=dict(choice=dict(
            name='禁密', args=['职员', '放弃', ';'])))))
        labels.extend(turn)
    return config, labels


def fixtures():
    yield '乙', *fs([2, 1]), H
    yield '乙竖', *fs([2, 1], face='竖向移动'), H
    swapped, moves = fs([2, 1])
    left, right = swapped['roster'][2:]
    left['role'], right['role'] = right['role'], left['role']
    yield '乙换角', swapped, moves, H
    yield '甲', *fs([1]), H
    yield '丙', *fs([2, 2], 0), ['J']
    config, labels = fs([2, 2])
    answers = [dict(pick=dict(group=H, arg=dict(answer=dict(
        key=[card['name'], '单'], role=card['role']['front'])))) for card in config['roster']]
    yield '丁', config, labels + answers, H
    short = [x for x in json.loads(sample[1])['labels'] if x != 'auto']
    yield '戊', config, labels + short[-1:], ['J']
    yield '己', config, short, ['J']
    ll = cases[16]['inputs']
    config = dict(cases[16]['config'], loops=2)
    labels = deepcopy(ll[:9]) + deepcopy(ll[2:9])
    labels[1]['draw']['order'] = 'ACB'
    for name, tail, win in [('癸对', cases[18]['inputs'][-1:], ['1']),
                            ('癸转', ll[9:], ['0', '2']), ('癸错', ll[9:11], ['J'])]:
        tail = deepcopy(tail)
        tail[0]['pick']['group'] = ['1']
        for row in tail[1:]:
            row['pick']['group'] = ['0', '2']
        if name == '癸错':
            tail[-1]['pick']['arg']['answer']['role'] = '平民'
        yield name, config, labels + tail, win
    yield 'WM对照', cases[12]['config'], cases[12]['inputs'], ['J']


def audit(q, name, config, inputs, win):
    start = q('initialize', config=config)['id']
    run = q('expand', start, labels=inputs)
    end = run['result']['id']
    assert q('outcome', end) == win
    initial = {s: q('observe', start, seat=s)['initial'] for s in seats}
    assert initial['J']['secret']['roster'] == config['roster']
    assert all(initial[s] == dict(initial['J'], secret=None) for s in H)
    views = {s: [] for s in seats}
    groups, public, cuts, sizes = [], [], [], []
    snapshots = {}
    current = start
    for i, label in enumerate(run['labels'] + [None]):
        menu = q('domain', current)
        if label != 'auto':
            snapshots[i] = public.copy()
            for s in seats:
                expected = dict(initial=initial[s], messages=views[s])
                assert q('observe', current, seat=s) == expected, (i, s)
                assert q('observe', end, seat=s, length=i) == expected, (i, s)
            for j, s in enumerate(H):
                grouped = q('observeGrouped', end, audience=s, length=i)
                assert grouped['choiceGroups'] == [[g[j]] for g in groups if g[j]]
                assert grouped['views'] == [dict(initial=initial[s], messages=views[s])]
            joint = q('observeGrouped', end, audience='joint', authorized=True, length=i)
            assert joint['choiceGroups'] == groups
            assert joint['views'] == [dict(initial=initial[s], messages=views[s]) for s in H]
        if label is None:
            assert menu == dict(mode='终局', labels=[], group=[], discussion=[])
            assert q('outcome', current) == win and ['终局', win] in public
            break
        if label == 'auto':
            assert menu['mode'] == '自动'
        elif 'draw' in label:
            assert menu['mode'] == '抽' and label in menu['labels']
        else:
            arg = label['pick']['arg']
            kind = next(iter(arg))
            actor = label['pick']['group']
            assert menu['mode'] == '选' and menu['group'] == actor
            window = actor if kind in ('leader', 'vote', 'answer') else []
            assert menu['discussion'] == window, (i, menu['discussion'], kind)
            if kind == 'play':
                assert arg[kind]['cards'] in menu['hands'] and arg[kind]['targets'] in menu['positions']
            else:
                assert label in menu['labels']
            if kind == 'answer':
                sizes.append(len(menu['labels']))
            cuts.append(f"{i}/{' '.join(actor)}/{kind}/{' '.join(window) or '-'}")
        step = q('step', current, label=label)
        current = step['id']
        counts = [0, 0, 0]
        for m in step['entry']['messages']:
            audience, k, args = m['audience'], m['kind'], m['args']
            if set(audience) == set(seats):
                public.append([k, args])
            if k in ('轮末失败依据', '发生依据', '幕后效果'):
                assert audience == ['J']
            if k in ('暗置', '手牌', '选择', '字母'):
                assert len(audience) == 1
            if k == '暗置':
                assert audience == actor
            for s in audience:
                views[s].append([k, args])
                if k == '选择' and s in H:
                    counts[int(s)] += 1
        if any(counts):
            groups.append(counts)
    if name.startswith('癸'):
        for s, letter in zip(H, 'ACB'):
            assert [v for k, v in views[s] if k == '字母'] == [[letter]]
        assert all(k != '字母' for k, v in views['J'])
        assert public.count(['主人公死亡', []]) == 2
    elif config['m'] == 'FS':
        plots = [v[j+4] for k, v in public if k == '盘面' for j in range(len(v)-4)
                 if v[j:j+4] == ['实物', '学校', '密', '=']]
        expected = {'甲': ['1'], '乙': ['2', '撤下', '1'], '己': []}
        target = expected.get(name[0], ['2', '撤下', '2'])
        assert plots == target + (['撤下'] if name in ('丁', '戊') else []), plots
        assert public.count(['失败', []]) == plots.count('2')
        assert views['J'].count(['轮末失败依据', ['FS.R2']]) == plots.count('2')
        assert sizes == {'丁': [36, 27, 18, 9], '戊': [36], '己': [36]}.get(name, [])
        for s in seats:
            hands = [v for k, v in views[s] if k == '手牌']
            assert len(hands) == len(target[::2]) and hands == hands[:1]*len(hands)
    print(name, len(run['labels']), win, sizes, ' '.join(cuts), flush=True)
    return end, snapshots


def main():
    if not __debug__:
        raise RuntimeError('禁止关闭断言')
    release = json.loads((root / 'lean/audit/algebra/release.json').read_bytes())
    assert digest == release['程序']['forward'] == hashlib.sha256(exe.read_bytes()).hexdigest()
    with subprocess.Popen([exe], stdin=-1, stdout=-1, encoding='utf8') as proc:
        def q(op, id=0, **kw):
            print(json.dumps(dict(op=op, id=id, **kw)), file=proc.stdin, flush=True)
            response = json.loads(proc.stdout.readline())
            if 'error' in response:
                raise ValueError(op, response)
            return response['ok']

        ends = {}
        for case in fixtures():
            print('核对', case[0], flush=True)
            ends[case[0]], snapshots = audit(q, *case)
            if case[0] == '乙':
                baseline = snapshots
            elif case[0] == '乙换角':
                assert snapshots == baseline
            elif case[0] == '乙竖':
                assert snapshots[14] == baseline[14] and snapshots[20] != baseline[20]
        for n in (16, 17, 16):
            for s in seats:
                x, y = [q('observe', ends[key], seat=s, length=n) for key in ('乙', '乙竖')]
                assert (x != y) == (s == '0' or n == 17)
        print('逐席、分组、揭示与截回通过')


if __name__ == '__main__':
    main()

