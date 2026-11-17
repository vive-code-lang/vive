"""Compare the ordered diagnostics of FFmpeg's independently scheduled CLI workers."""


def worker_messages(log):
    workers = {}
    for line in log.splitlines():
        prefix, delimiter, message = line.partition(b"]")
        name = prefix if delimiter else b""
        workers.setdefault(name, []).append(message if delimiter else line)
    return workers
