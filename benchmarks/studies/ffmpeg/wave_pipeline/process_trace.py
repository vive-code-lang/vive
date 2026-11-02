"""Replay the original Linux file and pipe system-call observations."""
import re
import subprocess


def observe(original, programs, directory):
    size = original.SIZES[0]
    data = original.wave((size - 58) // 2)
    source = directory / "trace-input.wav"
    source.write_bytes(data)
    result = {}
    for label, stdin, stdout in (("file-to-file", False, False), ("stdin-to-file", True, False),
                                 ("stdin-to-stdout", True, True)):
        target = directory / (label + ".wav")
        stock_target = directory / (label + "-stock.wav")
        trace = directory / (label + ".trace")
        source_arg = "pipe:0" if stdin else str(source)
        argv = original.args(source_arg, "pipe:1" if stdout else str(target))
        reference_argv = original.args(source_arg, "pipe:1" if stdout else str(stock_target))
        checked = subprocess.run(["strace", "-f", "-qq", "-e", "trace=process,openat,mmap,read,write,lseek",
                                  "-o", trace, programs[1][1], *argv], input=data if stdin else None,
                                 capture_output=True, check=True)
        stock = subprocess.run([programs[0][1], *reference_argv], input=data if stdin else None,
                               capture_output=True, check=True)
        got = checked.stdout if stdout else target.read_bytes()
        want = stock.stdout if stdout else stock_target.read_bytes()
        if got != want or checked.stderr or stock.stderr:
            raise ValueError(f"traced {label} output differs from stock")
        calls = trace.read_text()
        row = {"exit": checked.returncode, "output_bytes": len(got), "execve": len(re.findall(r"\bexecve\(", calls)),
               "fork_or_clone": len(re.findall(r"\b(?:vfork|fork|clone|clone3)\(", calls)),
               "tmpfile": "O_TMPFILE" in calls, "seek_back_to_zero": bool(re.search(r"lseek\(\d+, 0, SEEK_SET\)", calls))}
        if not stdin:
            mapping = re.search(rf"mmap\(NULL, {size}, PROT_READ, MAP_PRIVATE, \d+, 0\)", calls)
            row["input_mapping"] = mapping.group() if mapping else None
        result[label] = row
    return result
