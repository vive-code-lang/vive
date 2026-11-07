"""Durable one-request Claude transport; no language grading or model fallback."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import resource
import signal
import subprocess
import tempfile
import time


def need(value, message):
    if not value: raise ValueError(message)


def durable(path, raw):
    """Caller owns a fresh private directory. Replacement never follows a link."""
    path=Path(path);temporary=path.with_name(path.name+'.next')
    need(not path.is_symlink() and not temporary.exists(),'unsafe journal destination')
    with temporary.open('xb') as stream:
        os.fchmod(stream.fileno(),0o600);stream.write(raw);stream.flush();os.fsync(stream.fileno())
    temporary.replace(path)
    fd=os.open(path.parent,os.O_RDONLY|os.O_DIRECTORY)
    try: os.fsync(fd)
    finally: os.close(fd)


def save(path, value):
    durable(path,(json.dumps(value,indent=2,allow_nan=False)+'\n').encode())


def read_json(raw):
    def pairs(items):
        result={}
        for key,value in items:
            need(key not in result,'duplicate provider field: '+key);result[key]=value
        return result
    def invalid(value): raise ValueError('nonfinite provider value: '+value)
    return json.loads(raw,object_pairs_hook=pairs,parse_constant=invalid)


def host_snapshot():
    value=resource.getrusage(resource.RUSAGE_CHILDREN)
    return {k:getattr(value,k) for k in ('ru_utime','ru_stime','ru_maxrss','ru_inblock','ru_oublock',
                                        'ru_minflt','ru_majflt','ru_nvcsw','ru_nivcsw')}


def host_delta(before, after):
    return dict(waited_children_deltas={k:after[k]-before[k] for k in before if k!='ru_maxrss'},
        cumulative_children_maxrss_kib=after['ru_maxrss'],attempt_peak_rss_kib=None,
        limits='Serial waited-child accounting; cumulative maxrss is not an isolated attempt peak. Unreaped or independently running descendants remain outside these counters.')


def ask(argv, prompt, out, environment, *, timeout=900):
    """Intent is synced BEFORE Popen. An orphan is never automatically retried.

    Persist raw streams even for nonzero/timeout/interruption. A bounded second
    drain follows owned-process-group kill; no unbounded post-timeout wait.
    The outer study persists its meter.begin before invoking this function.
    """
    out=Path(out)
    need(out.resolve()==out and not out.exists(),'fresh canonical exchange directory')
    need(type(prompt) is bytes and type(timeout) is int and 0<timeout<=900,'request form/timeout')
    out.mkdir(mode=0o700,parents=True)
    # Keep the provider outside repository ancestors as well as disabling its
    # customizations. The task's evidence directory is not an isolated cwd.
    isolated=Path(tempfile.mkdtemp(prefix='vive-e05-supplied-',dir='/tmp'))
    request=dict(schema='E05-provider-request/1',status='intent',argv=list(argv),cwd=str(isolated),
        timeout_seconds=timeout,started_utc=datetime.now(timezone.utc).isoformat(),
        prompt=dict(bytes=len(prompt),sha256=hashlib.sha256(prompt).hexdigest()),
        environment=dict(environment),pid=None,outcome='orphan',exit_code=None,
        stdout_bytes=0,stderr_bytes=0,provider=None,provider_parse_error=None)
    try:
        durable(out/'prompt.utf8',prompt);save(out/'request.json',request)
    except BaseException:
        isolated.rmdir();raise
    start=time.monotonic();process=None;host_before=host_snapshot()
    stdout=stderr=b''
    try:
        process=subprocess.Popen(argv,cwd=isolated,env=environment,stdin=subprocess.PIPE,
                                 stdout=subprocess.PIPE,stderr=subprocess.PIPE,start_new_session=True)
        try:
            request.update(status='launched',pid=process.pid);save(out/'request.json',request)
            stdout,stderr=process.communicate(prompt,timeout=timeout)
            request['outcome']='submitted' if process.returncode==0 else 'provider-error'
        except BaseException as error:
            request['outcome']='timeout' if isinstance(error,subprocess.TimeoutExpired) else 'interrupted'
            request['exception']=dict(type=type(error).__name__,message=str(error))
            try: os.killpg(process.pid,signal.SIGKILL)
            except ProcessLookupError: pass
            try: stdout,stderr=process.communicate(timeout=15)
            except subprocess.TimeoutExpired as drain:
                stdout,stderr=drain.output or b'',drain.stderr or b''
                request['drain_incomplete']=True
                process.stdout.close();process.stderr.close()
                try: process.wait(timeout=5)
                except subprocess.TimeoutExpired: request['unreaped_pid']=process.pid
        request['exit_code']=process.returncode
    except BaseException as error:
        request['exception']=dict(type=type(error).__name__,message=str(error))
    finally:
        request.update(status='settled',seconds=time.monotonic()-start,
                       stdout_bytes=len(stdout),stderr_bytes=len(stderr),
                       host=host_delta(host_before,host_snapshot()))
        if not request.get('unreaped_pid'):
            try: isolated.rmdir();request['cwd_cleanup']='removed-empty'
            except OSError: request['cwd_cleanup']='retained-nonempty'
        try:
            value=read_json(stdout)
            need(type(value) is dict,'provider response is not one object')
            request['provider']=value
        except (ValueError,UnicodeError) as error:
            request['provider_parse_error']=dict(type=type(error).__name__,message=str(error))
        try:
            durable(out/'stdout.bin',stdout);durable(out/'stderr.bin',stderr)
            save(out/'request.json',request)
        except BaseException as error:
            # The caller can still retain known usage when a final journal write
            # fails after the provider has returned. This remains a failed run.
            error.e05_exchange=request;error.stdout=stdout;error.stderr=stderr
            raise
    # The caller settles its ledger even on operational failure, then stops.
    # Signals are represented explicitly rather than dropping their usage bytes.
    return request


def feedback(stage, detail, root):
    raw=json.dumps(dict(stage=stage,detail=detail),sort_keys=True,allow_nan=False).replace(str(root),'$VIVE_ROOT').encode()
    marker=b'\n[feedback truncated at 4096 UTF-8 bytes]'
    if len(raw)<=4096: return raw
    return raw[:4096-len(marker)].decode('utf-8',errors='ignore').encode()+marker
