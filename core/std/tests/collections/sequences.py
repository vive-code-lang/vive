"""Exercise vector and deque growth, indexing, ordering and use after drop."""
import random
import subprocess

from check import BACKEND, CORE, DENY_SEQUENCE_GROWTH, HERE, MAX, Trace, check, growth, replay


def sequence(root, vector=False, refuse=False):
    prefix = 'vec' if vector else 'seq'
    t = Trace(root, prefix)
    model = []
    push_back, pop_back = ('vec_push', 'vec_pop') if vector else ('seq_push_back', 'seq_pop_back')

    def push(word, front=False, ok=True):
        t.call('seq_push_front' if front else push_back, value=word, expect=ok)
        if ok:
            model.insert(0 if front else len(model), word)

    def pop(front=False):
        op = 'seq_pop_front' if front else pop_back
        if model:
            t.call(op, result=model.pop(0 if front else -1))
        else:
            t.call(op, expect=False)

    pop()
    if not vector:
        pop(True)
    for word in (0, MAX, 2, 3, 4, 5, 6, 7):
        push(word)
    if not vector:
        for i in range(3):
            pop(True)
            push(100 + i)
    if refuse:
        push(42, front=not vector, ok=False)
    else:
        push(42, front=not vector)
        for i in range(25):
            push(MAX - i if i % 2 else i, front=not vector and i % 3 == 0)
    t.call(prefix + '_len', result=len(model))
    for i, value in enumerate(model):
        t.call(prefix + '_get', index=i, result=value)
    for i in (len(model), MAX):
        t.call(prefix + '_get', index=i, expect=False)
        t.call(prefix + '_set', index=i, value=MAX, expect=False)
    rng = random.Random(23)
    for _ in range(12):
        i = rng.randrange(len(model))
        word = rng.getrandbits(64)
        t.call(prefix + '_set', index=i, value=word)
        model[i] = word
    while model:
        pop(front=not vector and len(model) % 2 == 0)
    pop()
    push(MAX)
    pop()
    return t.source()


def check_rejected(root):
    src = root / 'after-drop.vive'
    src.write_text('import std.sequence (Vector, vec_init, vec_drop, vec_pop)\n'
                   'pub proc main in %Vector.empty ok - err -\n'
                   '  call vec_init else failed_init\n  call vec_drop else failed_init\n'
                   '  call vec_pop -> done done\ndone:\n  cleanup\n  return ok\n'
                   'failed_init:\n  return err\nend\n')
    result = subprocess.run([BACKEND, src], cwd=CORE, capture_output=True, text=True)
    assert result.returncode == 1 and not result.stdout, result
    assert 'vec_pop' in result.stderr and 'not definitely live' in result.stderr, result.stderr


def sequences(programs):
    root = programs.work
    for name, vector in [('vector', True), ('deque', False)]:
        assert growth(programs, name, sequence(root, vector), sequence(root, vector, refuse=True),
                      DENY_SEQUENCE_GROWTH) == 1
    for name in ('orders', 'indices', 'intervals', 'drains', 'deque_keys', 'list_membership', 'slice_keys'):
        check(programs, name, (HERE / (name + '.vive')).read_text())
    check_rejected(root)
    print('Vector and deque model traces, allocation refusals, list membership, orders, indices and use after drop passed')


if __name__ == '__main__':
    replay(sequences)
