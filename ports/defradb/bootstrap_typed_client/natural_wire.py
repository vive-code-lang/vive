"""Length-prefixed requests for the checked natural-document example."""
import subprocess


def frame(body):
    return bytes([len(body)]) + body


def integer(value):
    return b'\x01' + value.to_bytes(8, 'big', signed=True)


def bind_schema(version, *fields):
    declarations = b''.join(bytes([kind]) + frame(name.encode()) for kind, name in fields)
    return bytes([1, 17, len(fields)]) + version.encode() + declarations


def members(fields):
    return b''.join(bytes([slot]) + frame(value) for slot, value in fields)


def create(*fields):
    return bytes([1, 18, len(fields)]) + members(fields)


def patch(doc_id, *fields):
    if len(fields) == 1:
        slot, value = fields[0]
        return bytes([1, 20, slot]) + doc_id + frame(value)
    return bytes([1, 24, len(fields)]) + doc_id + members(fields)


def exchange(client, journal, *requests, mode='--journal'):
    output = subprocess.run([client, mode, journal], input=b''.join(map(frame, requests)),
                            stdout=subprocess.PIPE, check=True).stdout
    replies = []
    for _ in requests:
        width = output[0]
        replies.append(output[1:1 + width])
        output = output[1 + width:]
    assert not output
    return replies
