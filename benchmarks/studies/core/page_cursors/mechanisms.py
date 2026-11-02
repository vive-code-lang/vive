"""The six C interventions used to isolate cursor promotion and loop control."""
import re


def page_worker(unit):
    worker, _ = unit.split('bool vive_copy_page(', 1)
    return worker.replace('static inline bool vv_p_0', '__attribute__((visibility("hidden"))) bool page_worker')


def intervention(source, role):
    head, body = source.split(') {\n  uint64_t s8;', 1)
    worker, helpers = body.split('\n}\n\nstatic inline bool vv_p_1', 1)
    if role in ('count', 'both', 'fastcount'):
        worker = worker.replace('vv_span_end_1 = (*a4) + n * UINT64_C(6);', 'vv_span_end_1 = n;')
        worker = worker.replace('if ((*a4) < vv_span_end_1)', 'if (--vv_span_end_1)')
    declaration = '\n  uint64_t s8;'
    if role in ('promoted', 'both'):
        for i in (4, 5):
            worker = worker.replace(f'(*a{i})', f'cursor{i}')
        declaration += '\n  uint64_t cursor4 = *a4, cursor5 = *a5;'
        worker = re.sub(r'return (true|false);', r'*a4 = cursor4; *a5 = cursor5; return \1;', worker)
    result = head + ') {' + declaration + worker + '\n}\n\nstatic inline bool vv_p_1' + helpers
    if role in ('fast', 'fastcount'):
        result = result.replace('uint64_t vv_span_end_1;', 'uint64_t vv_span_end_1, cursor4, cursor5;')
        result = result.replace('goto L1_span_1; } goto L1;', 'cursor4 = *a4; cursor5 = *a5; goto L1_span_1; } goto L1;', 1)
        before, body = result.split('L1_span_1:', 1)
        loop, after = body.split('\n#endif\n}', 1)
        loop = loop.replace('(*a4)', 'cursor4').replace('(*a5)', 'cursor5')
        exits = sorted(set(re.findall(r'goto L(\d+);', loop)))
        loop = re.sub(r'goto L(\d+);', r'goto Flush\1;', loop)
        spills = '\n'.join(f'Flush{x}: *a4 = cursor4; *a5 = cursor5; goto L{x};' for x in exits)
        result = before + 'L1_span_1:' + loop + '\n' + spills + '\n#endif\n}' + after
    return result
