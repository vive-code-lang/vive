"""Observe source and archived providers, including owned vectors and borrowed cursors."""
import ctypes
import shutil

from check import HERE, ROOT, invoke, run
from mixed_oracle import WORD, module


def manifest(pkg):
    return f'[package]\nlanguage="1"\nname="{pkg.name}"\nversion="1"\n'


def owned_provider_package(tmp):
    fixtures = HERE / 'bag'
    bag, client = tmp/'bag', tmp/'application'
    bag.mkdir()
    client.mkdir()
    shutil.copy(fixtures / 'bag.vive', bag / 'lib.vive')
    source = client / 'lib.vive'
    shutil.copy(fixtures / 'application.vive', source)
    (bag / 'vive.toml').write_text(manifest(bag) + '[dependencies]\nstd={modules=["owned_vector"]}\n')
    cache = tmp / 'bag-cache'
    invoke(bag, cache, 'pack', '-o', tmp / 'bag.vpkg')
    (client / 'vive.toml').write_text(manifest(client) + '[dependencies]\nbag={artifact="../bag.vpkg"}\n'
                                    '[exports]\n"observe"="vive_run"\n')
    out = client / 'bag.so'
    invoke(client, cache, 'build', '-o', out)
    run = ctypes.CDLL(str(out)).vive_run
    run.restype = ctypes.c_bool
    run.argtypes = [WORD]*4 + [ctypes.POINTER(WORD)]*4
    for inputs, expected in [((3,1,3,False), [0,6,3,3]), ((1,4,2,True), None)]:
        words = [WORD(99) for _ in range(4)]
        assert run(*inputs,*map(ctypes.byref,words)) == (expected is not None)
        assert [word.value for word in words] == (expected or [99]*4)
    source.write_text(source.read_text().replace('v.release(move numbers)','v.discard(move numbers)'))
    invoke(client, cache, 'check', error='v.discard')
    print('The archived bag transfers an opaque owner and keeps its disposer private.')


def borrowed_deque_package(tmp):
    """Keep the issuer and the helper in separate, independently packed libraries."""
    fixtures = ROOT / 'surface/tests/modules/composition'
    queue, pair, app = (tmp / name for name in ('deque_view','pair','borrowed'))
    cache = tmp / 'deque-cache'
    for pkg in (queue, pair, app):
        pkg.mkdir()
    std = 'std={modules=["owned_deque"]}\n'
    shutil.copy(fixtures / 'deque_view.vive', queue / 'lib.vive')
    (queue / 'vive.toml').write_text(manifest(queue) + '[dependencies]\n' + std)
    (pair / 'vive.toml').write_text(manifest(pair) + module('api','call.vive','body.vive',interface='api.vive')
                                    + '[dependencies]\ndeque_view={path="../deque_view"}\n')
    api = pair / 'api.vive'
    contract = '(edit left:&Queue, edit right:&Queue, edit pos:Iter@left):word\n'
    header = 'import deque_view (Queue, Iter)\n' + 'pub fn step' + contract + 'pub fn via' + contract
    api.write_text(header)
    (pair / 'call.vive').write_text("""implements via in q spare cursor result?
  call step q spare cursor result ?
  return ok
end
""")
    (pair / 'body.vive').write_text("""import deque_view (step as item)
implements step(parent,spare,cursor)
  return item(edit parent,edit cursor)?
""")
    for origin, error in [('parent',"unknown borrow source 'parent'"),('right','different view')]:
        api.write_text(header.replace('@left','@'+origin,1))
        invoke(pair, cache, 'check', error=error)
    api.write_text(header)

    src = (fixtures / 'deque_helpers.vive').read_text()
    src = 'import pair.api (step as paired, via as advance)\n' + src.replace(
        'step(edit q,edit a)? + step(edit q,edit b)?',
        'advance(edit q,edit other,edit a)? + paired(edit q,edit other,edit b)?')
    client = app / 'lib.vive'
    client.write_text(src)
    together = tmp / 'together.toml'
    together.write_text('[package]\nlanguage="1"\nname="together"\nversion="1"\n[dependencies]\n' + std
        + module('deque_view','deque_view/lib.vive')
        + module('pair.api','pair/call.vive','pair/body.vive',interface='pair/api.vive')
        + module('borrowed','borrowed/lib.vive'))
    assert invoke(together, cache, 'run','--entry','borrowed.run','--inputs','1') == dict(status='ok',result=124)
    for mode in ('source','bodies','objects'):
        if mode == 'bodies':
            for pkg in (queue, pair):
                for kind, flags in [('bodies',['--body','*']), ('objects',['--no-summaries'])]:
                    invoke(pkg, cache, 'pack', *flags, '-o', tmp/f'{pkg.name}-{kind}.vpkg')
            shutil.rmtree(queue)
            shutil.rmtree(pair)
        deps = [f'{p.name}={{path="../{p.name}"}}' if mode == 'source' else
                f'{p.name}={{artifact="../{p.name}-{mode}.vpkg"}}' for p in (queue,pair)]
        (app / 'vive.toml').write_text(manifest(app) + '[exports]\n"run"="vive_run"\n[dependencies]\n'
                                       + std + '\n'.join(deps))
        work = cache if mode == 'source' else tmp / f'deque-{mode}'
        out = app / f'{mode}.so'
        invoke(app, work, 'build','-o',out)
        run = ctypes.CDLL(str(out)).vive_run
        run.argtypes = [WORD,ctypes.POINTER(WORD)]
        run.restype = ctypes.c_bool
        for x, expected in [(1,124), (5,0), (2**64-1,None)]:
            if mode != 'objects':
                ref = invoke(app,work,'run','--entry','run','--inputs',str(x))
                assert ref == dict(status='err' if expected is None else 'ok',result=expected), ref
            n = WORD(77)
            actual = (run(x,ctypes.byref(n)), n.value)
            assert actual == ((False,77) if expected is None else (True,expected)), (mode,x,actual)
        client.write_text(src.replace('paired(edit q,edit other,edit b)', 'paired(edit other,edit q,edit b)'))
        invoke(app, work, 'check', error='different view')
        client.write_text(src)
    print('Source and archived deque helpers retain both cursors and reject a substituted parent.')


if __name__ == "__main__":
    run(owned_provider_package, borrowed_deque_package)
