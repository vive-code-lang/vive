"""Read the Linux CPU ticks used to qualify physical sibling activity."""
from pathlib import Path


def sibling_of(cpu):
    if cpu is None:
        return None
    topology = Path(f'/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list')
    if not topology.is_file():
        return None
    for part in topology.read_text().strip().split(','):
        lo, *hi = map(int, part.split('-'))
        for sibling in range(lo, (hi[0] if hi else lo) + 1):
            if sibling != cpu and sample(sibling) is not None:
                return sibling
    return None


def sample(cpu):
    if cpu is None:
        return None
    with Path('/proc/stat').open() as stat:
        for line in stat:
            fields = line.split()
            if fields and fields[0] == f'cpu{cpu}':
                ticks = list(map(int, fields[1:9]))
                idle = ticks[3] + ticks[4]
                return sum(ticks) - idle, idle
    return None


def delta(cpu, before, after):
    if before is None or after is None:
        return {}
    return dict(sibling_cpu=cpu, sibling_busy_jiffies=after[0]-before[0],
                sibling_idle_jiffies=after[1]-before[1])
