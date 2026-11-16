"""Inspect the arms and procedure signatures of a scoped Core parallel instruction."""


def dispatch_arms(core):
    dispatch, = (line.strip() for line in core.splitlines() if line.strip().startswith('parallel '))
    operands = dispatch.removeprefix('parallel ').split(' -> ')[0]
    return [arm.split() for arm in operands.split(' | ')]


def worker_headers(core):
    headers = {line.split('proc ', 1)[1].split()[0]: line for line in core.splitlines()
               if line.startswith(('proc ', 'private proc '))}
    return [headers[arm[0]] for arm in dispatch_arms(core)]
