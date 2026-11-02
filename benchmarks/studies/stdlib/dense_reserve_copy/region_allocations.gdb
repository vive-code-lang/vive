set pagination off
set confirm off
set disable-randomization off
set environment LD_BIND_NOW 1
set breakpoint pending on
python
import gdb
import json
import os

regions = []

def reg(name):
    return int(gdb.parse_and_eval('$' + name))

class AllocationResult(gdb.FinishBreakpoint):
    def __init__(self, old, row):
        super().__init__(gdb.newest_frame(), internal=True)
        self.old = old
        self.row = row

    def stop(self):
        result = reg('rax')
        self.row.update(returned_same_address=result == self.old, success=result != 0)
        return False

class Call(gdb.Breakpoint):
    def __init__(self, location, name):
        super().__init__(location, internal=True)
        self.name = name

    def stop(self):
        row = dict(call=self.name)
        if self.name == 'realloc':
            row.update(size=reg('rsi'), nonnull_input=reg('rdi') != 0)
            AllocationResult(reg('rdi'), row)
        elif self.name == 'calloc':
            row.update(count=reg('rdi'), size=reg('rsi'))
        elif self.name == 'malloc':
            row.update(size=reg('rdi'))
        elif self.name == 'free':
            row.update(nonnull=reg('rdi') != 0)
        else:
            size = reg('rdx')
            row.update(bytes=size, destination_minus_source=reg('rdi') - reg('rsi'))
            if size == 65536 and row['destination_minus_source'] in (8, 16):
                data = bytes(gdb.selected_inferior().read_memory(reg('rsi'), size))
                row['occupied_flags'] = data.count(1)
        regions[-1].append(row)
        return False

hooks = []
for index in range(int(os.environ['RING_CALLS'])):
    gdb.Breakpoint('ring_start', temporary=True, internal=True)
    gdb.execute('run' if not index else 'continue')
    regions.append([])
    if not hooks:
        hooks = [Call('__libc_' + name, name) for name in ('malloc', 'calloc', 'realloc', 'free')]
        bias = int(gdb.parse_and_eval('(unsigned long)&ring_start')) - int(os.environ['RING_SYMBOL'], 16)
        copies = {}
        for name, address in json.loads(os.environ['RING_GOT']).items():
            target = int(gdb.parse_and_eval('*(unsigned long*)' + str(bias + address)))
            copies.setdefault(target, []).append(name)
        hooks.extend(Call('*' + str(target), '/'.join(sorted(names))) for target, names in copies.items())
    for hook in hooks:
        hook.enabled = True
    gdb.Breakpoint('ring_stop', temporary=True, internal=True)
    gdb.execute('continue')
    for hook in hooks:
        hook.enabled = False
gdb.execute('continue')
print('RESERVE_REGIONS ' + json.dumps(regions, separators=(',', ':')))
end
