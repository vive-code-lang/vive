"""Read the original public rational client and compare its paired operation timings."""
import statistics
import subprocess

OPERATIONS = ('av_reduce', 'av_mul_q', 'av_div_q', 'av_add_q', 'av_sub_q', 'av_d2q',
              'av_nearer_q', 'av_find_nearest_q_idx', 'av_q2intfloat', 'av_gcd_q')
FIELDS = ('pid', 'cpu_begin', 'cpu_end', 'iterations', 'wall_ns', 'thread_ns', 'utc_begin_ns',
          'utc_end_ns', 'voluntary_switches', 'involuntary_switches', 'warm_sum', 'result_sum')


def public_call(program, op, iterations, cpu):
    values = subprocess.check_output([program, str(op), str(iterations)], text=True).split()
    row = dict(zip(FIELDS, map(int, values), strict=True))
    if (row['cpu_begin'], row['cpu_end'], row['iterations']) != (cpu, cpu, iterations):
        raise ValueError(row)
    return row


def check_outputs(rows):
    assert len({(r['warm_sum'], r['result_sum']) for r in rows}) == 1


def historical_summary(rows, names, batches):
    out = {}
    for name, iterations in zip(OPERATIONS, batches):
        selected = [r for r in rows if r['operation'] == name]
        groups = [{r['arm']: r['wall_ns'] for r in selected if r['pair'] == block} for block in range(12)]
        ns = {arm: statistics.median(g[arm] / iterations for g in groups) for arm in names}
        ratios = {}
        for index, later in enumerate(names):
            for earlier in names[:index]:
                paired = [g[later] / g[earlier] for g in groups]
                low, _, high = statistics.quantiles(paired, n=4, method='inclusive')
                ratios[f'{later}/{earlier}'] = dict(median=statistics.median(paired), iqr=[low, high])
        out[name] = dict(iterations=iterations, ns_call=ns, paired_ratio=ratios)
    return out
