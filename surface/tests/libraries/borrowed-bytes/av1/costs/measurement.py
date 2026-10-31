"""Linux subprocess accounting without cumulative-RSS attribution between calls."""
import os
from pathlib import Path
import signal
import subprocess
import time


def measured(argv, directory: Path, *, cwd: Path, timeout=180):
    directory.mkdir()
    started=time.perf_counter()
    with (directory/'stdout').open('wb') as stdout, (directory/'stderr').open('wb') as stderr:
        with subprocess.Popen(list(map(str,argv)),cwd=cwd,stdout=stdout,stderr=stderr,
                start_new_session=True) as child:
            expired=False
            while True:
                pid,status,usage=os.wait4(child.pid,os.WNOHANG)
                if pid:break
                if time.perf_counter()-started>timeout:
                    expired=True;os.killpg(child.pid,signal.SIGKILL)
                    _,status,usage=os.wait4(child.pid,0);break
                time.sleep(.001)
            child.returncode=os.waitstatus_to_exitcode(status)
    result=dict(exit_code=child.returncode,elapsed_seconds=time.perf_counter()-started,
        user_seconds=usage.ru_utime,system_seconds=usage.ru_stime,max_rss_kib=usage.ru_maxrss)
    if expired:result['outcome']='timeout'
    return result,(directory/'stdout').read_text(),(directory/'stderr').read_text()
