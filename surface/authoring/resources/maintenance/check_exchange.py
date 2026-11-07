"""Local process fault controls. Never starts Claude or any network client."""
import argparse
import errno
import importlib.util
import json
import os
from pathlib import Path
import sys


def need(value,message):
    if not value: raise ValueError(message)


def gone(pid):
    try: os.kill(pid,0)
    except OSError as error:
        need(error.errno==errno.ESRCH,'unexpected PID inspection failure');return
    raise ValueError('owned child survived cleanup')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--exchange',required=True,type=Path);p.add_argument('--output',required=True,type=Path)
    args=p.parse_args();out=args.output.absolute()
    need(not out.exists() and out.resolve()==out,'fresh local output required');out.mkdir(mode=0o700,parents=True)
    spec=importlib.util.spec_from_file_location('_controlled_exchange',args.exchange)
    x=importlib.util.module_from_spec(spec);spec.loader.exec_module(x)
    report=dict(schema='E05-exchange-controls/1',status='running',cases=[],provider_requests=0,
                mode='optimized' if sys.flags.optimize else 'normal',first_failure=None)
    def case(name,script,**kwargs):
        result=x.ask([sys.executable,'-c',script],b'input\r\n\xc3\xa9\n',out/name,
                     dict(PATH='/usr/bin:/bin',LC_ALL='C.UTF-8'),**kwargs)
        need((out/name/'prompt.utf8').read_bytes()==b'input\r\n\xc3\xa9\n','physical request bytes changed')
        need(result['pid'] is not None,'test process never launched');gone(result['pid'])
        need(Path(result['cwd']).parent==Path('/tmp') and Path(result['cwd']).name.startswith('vive-e05-supplied-')
             and not Path(result['cwd']).is_relative_to(out),'provider inherited repository ancestors')
        report['cases'].append(dict(id=name,result=result));return result
    try:
        # This handwritten JSON has usage11+13+17+19=60. It is a local stub,
        # never evidence of a real requested model, provider charge or availability.
        raw=b'{"result":"body\\r\\n","usage":{"input_tokens":11,"cache_creation_input_tokens":13,"cache_read_input_tokens":17,"output_tokens":19}}\r\n'
        success=case('raw-success','import sys;sys.stdin.buffer.read();sys.stdout.buffer.write('+repr(raw)+');sys.stderr.buffer.write(b"diagnostic\\r\\n")')
        need(success['outcome']=='submitted' and success['exit_code']==0 and success['provider']['result']=='body\r\n','successful result changed')
        need((out/'raw-success/stdout.bin').read_bytes()==raw and
             (out/'raw-success/stderr.bin').read_bytes()==b'diagnostic\r\n','physical streams changed')
        failed=case('known-nonzero','import sys;sys.stdout.buffer.write('+repr(raw)+');sys.exit(7)')
        need(failed['outcome']=='provider-error' and failed['exit_code']==7 and failed['provider']['usage']['output_tokens']==19,
             'nonzero discarded known provider fields')
        timed=case('timeout','import sys,time;sys.stdout.buffer.write(b"partial");sys.stdout.buffer.flush();time.sleep(30)',timeout=1)
        need(timed['outcome']=='timeout' and timed['provider'] is None and timed['stdout_bytes']==7 and
             timed['exit_code'] is not None,'timeout/refusal lost partial streams or child')
        original=x.save
        def fail_after_launch(path,value):
            if value.get('status')=='launched': raise OSError('injected launched journal failure')
            return original(path,value)
        x.save=fail_after_launch
        journal=case('launched-journal-failure','import time;time.sleep(30)')
        x.save=original
        need(journal['outcome']=='interrupted' and journal['exception']['message']=='injected launched journal failure',
             'postlaunch journal failure misclassified')
        def fail_settlement(path,value):
            if value.get('status')=='settled': raise OSError('injected final journal failure')
            return original(path,value)
        x.save=fail_settlement
        try:
            x.ask([sys.executable,'-c','import sys;sys.stdout.buffer.write('+repr(raw)+')'],
                  b'input',out/'settled-journal-failure',dict(PATH='/usr/bin:/bin'))
        except OSError as error:
            collected=error.e05_exchange;gone(collected['pid'])
            need(collected['provider']['usage']['output_tokens']==19 and error.stdout==raw and
                 (out/'settled-journal-failure/stdout.bin').read_bytes()==raw,'known reply lost on final journal failure')
            report['cases'].append(dict(id='settled-journal-failure',collected=collected))
        else: raise ValueError('final journal failure disappeared')
        x.save=original
        def fail_intent(path,value):
            if value.get('status')=='intent': raise OSError('injected intent failure')
            return original(path,value)
        x.save=fail_intent
        marker=out/'must-not-launch'
        try:
            x.ask([sys.executable,'-c','from pathlib import Path;Path('+repr(str(marker))+').touch()'],b'input',out/'intent-failure',{})
        except OSError as error: need(str(error)=='injected intent failure','wrong intent refusal')
        else: raise ValueError('intent failure proceeded')
        x.save=original;need(not marker.exists(),'request launched before durable intent')
        report['cases'].append(dict(id='intent-failure',launched=False))
        for name,value in [('duplicate',b'{"x":1,"x":2}'),('nonfinite',b'{"x":NaN}')]:
            malformed=case(name,'import sys;sys.stdout.buffer.write('+repr(value)+')')
            need(malformed['provider'] is None and malformed['provider_parse_error'] is not None,'malformed JSON accepted')
        short=x.feedback('ordinary',{'message':'\u00e9'},Path('/no-private-root'))
        need(json.loads(short)=={'stage':'ordinary','detail':{'message':'\u00e9'}},'short feedback changed')
        long=x.feedback('long',{'message':'\u00e9'*5000},Path('/no-private-root'))
        need(len(long)<=4096 and long.decode().endswith('[feedback truncated at 4096 UTF-8 bytes]'),'UTF8 feedback bound failed')
        report['cases'].append(dict(id='feedback-bound',bytes=len(long),valid_utf8=True))
        need(len(report['cases'])==9,'missing process controls')
        report['status']='passed-E05-exchange-controls'
    except BaseException as error:
        report.update(status='failed-E05-exchange-controls',first_failure=dict(type=type(error).__name__,message=str(error)))
    x.save=original if 'original' in locals() else x.save
    x.save(out/'controls.json',report)
    print(report['status']);return 0 if report['first_failure'] is None else 1


if __name__=='__main__': raise SystemExit(main())
