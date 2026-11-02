"""Read the registered wall and process CPU clocks from the native resident."""
import json
from pathlib import Path
import re
import resource
import subprocess
import sys
import time


def observe(expected,program,packets,saved=None,passes=5):
    golden = Path(expected).read_bytes()
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    start = time.monotonic_ns()
    child = subprocess.Popen([program,str(passes),packets],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    output,errors = child.communicate()
    wall = time.monotonic_ns()-start
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    match = re.fullmatch(rb'resident_ns=(\d+) cpu_ns=(\d+) frames=(\d+) pid=(\d+)\n',errors)
    frames = 128*passes
    if child.returncode or output!=golden or not match or int(match[3])!=frames or int(match[4])!=child.pid:
        raise ValueError('the VCR1 resident changed its frame count, process identity or complete film')
    if saved is not None:
        Path(saved).write_bytes(output)
    marked_wall,marked_cpu = int(match[1]),int(match[2])
    sample = dict(operation_ns=marked_wall,registered_cpu_ns=marked_cpu,wall_ns=wall,
                  user_ns=round((after.ru_utime-before.ru_utime)*1e9),system_ns=round((after.ru_stime-before.ru_stime)*1e9),
                  output_bytes=len(output),stderr_bytes=len(errors),minor_faults=after.ru_minflt-before.ru_minflt,
                  major_faults=after.ru_majflt-before.ru_majflt,
                  voluntary_switches=after.ru_nvcsw-before.ru_nvcsw,involuntary_switches=after.ru_nivcsw-before.ru_nivcsw)
    return dict(operation_ns=marked_wall,registered_cpu_ns=marked_cpu,children=1,frames_per_child=frames,
                verified_output_bytes_per_child=len(output),child_samples=[sample])


if __name__=='__main__':
    expected,saved,program,packets,passes = sys.argv[1:]
    print(json.dumps(observe(expected,program,packets,saved,int(passes)),separators=(',',':')))
