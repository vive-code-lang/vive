"""Original AVCodec packet and public initializer boundaries."""
from pathlib import Path

from reservation_products.counter_build import build, fate_file, native_jobs
from reservation_products.guest import Case, Region

PACKET_SERVICES = tuple('vive_dvdenc_'+name for name in
                        ('field', 'count', 'select', 'map', 'control', 'compose', 'packet', 'header'))


def init_fields(output):
    fields = output.read_bytes().splitlines()[0].decode().split()
    return {name: int(value) for name, value in zip(fields[::2], fields[1::2])}


def init_bytes(output):
    fields = init_fields(output)
    if fields['open'] or fields['errno']:
        raise ValueError(f'DVD subtitle initializer returned {fields}')
    return b'\n'.join(output.read_bytes().splitlines()[1:])


def guest_cases(study, products, work, requested=None):
    wanted = products.requested_jobs if requested is None else requested
    inputs = {}
    if not wanted or any(name.startswith('dvd-') for name in wanted):
        if 'dvd' in products.inputs:
            inputs['dvd'] = Path(products.inputs['dvd'])
        else:
            fate_file(products, 'sub/vobsub.sub')
            inputs['dvd'] = fate_file(products, 'sub/vobsub.idx')
    if not wanted or any(name.startswith('pgs-') for name in wanted):
        inputs['pgs'] = (Path(products.inputs['pgs']) if 'pgs' in products.inputs
                         else fate_file(products, 'sub/pgs_sub.sup'))
    cases = []
    for name, media in inputs.items():
        for scope, limit in [('first', ['-frames:s', '1']), ('full', [])]:
            commands = {arm: [study.exe(products, arm), '-v', 'error', '-nostdin', '-i', media,
                              '-map', 's:0', '-c:s', 'dvdsub', *limit, '-f', 'data', 'pipe:1']
                        for arm in study.manifest['arms']}
            cases.append(Case(f'{name}-{scope}', commands, Region.callback('dvdsub_encode'),
                              1, 'packet history', services=PACKET_SERVICES))
    commands = {arm: [study.exe(products, arm).with_name('init-only'), '720', '576', 'DEFAULT',
                      '0', '-1', '0', '0'] for arm in study.manifest['arms']}
    cases.append(Case('initializer', commands, Region.callback('dvdsub_init'), 1, 'codec open',
                      observe=init_bytes, details=init_fields, services=('vive_dvdenc_init',)))
    return cases


def jobs(study, products, work):
    return native_jobs(guest_cases(study, products, work, products.requested_jobs or study.manifest['default_jobs']))
