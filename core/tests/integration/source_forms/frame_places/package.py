"""Check forwarded parameters across a package implementation boundary."""
import json
import shutil
import subprocess

from caller import CORE, run


def package_calls(work):
    project = work/'packet'
    shutil.copytree(CORE/'tests/integration/packages/mixed',project)
    (project/'policy.vive').write_text("""implements valid(input, index)
  if try invoke read(..)
    return value != 0
  return false
""")
    # Select the interface roles even when the reader uses different local names.
    (project/'reader.vive').write_text("""implements read in src offset decoded?
  bytes.read decoded src offset u32le ?
  return ok
end
""")
    for data, expected in [('01000000',1),('01',0)]:
        response = subprocess.check_output([CORE.parent/'vive','package','run',project,
                                            '--entry','packet.accept','--inputs','hex:'+data,'0',
                                            '--cache',work/'cache'])
        assert json.loads(response) == {'result':expected,'status':'ok'}


if __name__ == '__main__':
    run(package_calls)
