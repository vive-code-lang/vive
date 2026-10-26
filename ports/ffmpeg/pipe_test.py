"""Feed a CLI's real stdin pipe while independently draining its stdout and stderr."""
import subprocess
from threading import Thread


def drain_while_feeding(child, data, timeout=30):
    """Finish an existing Popen with piped stdin and return its stdout and stderr."""
    source,child.stdin=child.stdin,None
    failures=[]

    def feed():
        try:
            with source:
                remaining=memoryview(data)
                while remaining:
                    written=source.write(remaining)
                    remaining=remaining[written:]
        except BrokenPipeError:
            # A capped or refused command may stop reading before the producer.
            pass
        except OSError as error:
            failures.append(error)

    producer=Thread(target=feed)
    producer.start()
    try:
        output=child.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        child.kill()
        child.communicate()
        raise
    finally:
        producer.join()
    if failures: raise failures[0]
    return output


def pipe_output(argv, data, timeout=30):
    """Run a successful command on two real pipes and return its stdout."""
    with subprocess.Popen(argv,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE,bufsize=0) as child:
        out,err=drain_while_feeding(child,data,timeout)
        if child.returncode: raise AssertionError((argv,child.returncode,err))
        return out
