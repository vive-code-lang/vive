"""An independent MS-MMSP peer for FFmpeg's registered mmst: handler."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import socket
import struct

from avformat.protocols.check import capture


def command(kind, status=0):
    packet = bytearray(64)
    struct.pack_into('<III4s', packet, 0, 1, 0xb00bface, len(packet) - 16, b'MMS ')
    struct.pack_into('<HHI', packet, 36, kind, 4, status)
    return bytes(packet)


def data(stream, flags, body, sequence=0):
    return struct.pack('<IBBH', sequence, stream, flags, len(body) + 8) + body


def packets(parts):
    """The server sends a reply to each client command, then half-closes."""
    return {1: command(1), 0x18: command(0x15), 2: command(2), 5: command(6),
            0x15: command(0x11) + parts[0], 0x33: command(0x21), 7: command(5) + parts[1]}


def read_exact(sock, n):
    buf = bytearray()
    while len(buf) < n:
        try:
            part = sock.recv(n - len(buf))
        except ConnectionResetError:
            return b''
        if not part:
            return b''
        buf.extend(part)
    return bytes(buf)


@contextmanager
def service(dialogue, path='media'):
    commands = []
    with socket.create_server(('127.0.0.1', 0)) as server, ThreadPoolExecutor(1) as pool:
        server.settimeout(10)
        def serve():
            peer, _ = server.accept()
            with peer:
                peer.settimeout(10)
                while header := read_exact(peer, 12):
                    seq, magic, size = struct.unpack('<III', header)
                    assert seq == 1 and magic == 0xb00bface and 32 <= size <= 1024, header
                    packet = header + read_exact(peer, size + 4)
                    assert len(packet) == size + 16 and packet[12:16] == b'MMS ', packet
                    kind, direction = struct.unpack_from('<HH', packet, 36)
                    assert direction == 3, packet
                    commands.append(packet)
                    if kind == 0x0d:
                        return
                    if kind == 0x1b:
                        continue
                    answer = dialogue[kind]
                    fragment = isinstance(answer, tuple)
                    if fragment:
                        answer, = answer
                    if answer:
                        try:
                            peer.sendall(answer)
                        except (BrokenPipeError, ConnectionResetError):
                            return
                    if kind == 7 or fragment or not answer:
                        try:
                            peer.shutdown(socket.SHUT_WR)
                        except OSError:
                            return
        done = pool.submit(serve)
        try:
            yield f'mmst://127.0.0.1:{server.getsockname()[1]}/{path}', commands
        finally:
            done.result()


def trace(exe, dialogue, ops=(), path='media'):
    with service(dialogue, path) as (url, sent):
        reply = capture([exe, url, *ops], timeout=10)
    assert reply[0] == 0, reply
    return reply, sent


def kinds(frames):
    return [struct.unpack_from('<H', frame, 36)[0] for frame in frames]


def check(exe, build, mode, asf, local, real, chunks):
    header = asf((1, 13, 127))
    header_record = data(2, 8, header)
    media = data(4, 0, b'\x01Pi\xff', 7)
    good = packets((header_record, media + command(0x1e)))
    rows = []
    def run(dialogue, ops=(), path='media'):
        result = trace(exe, dialogue, ops, path)
        rows.append(result)
        return result
    (rc, result, err), frames = run(good, ['r15','r1000','r3','r29','r1','c0'], 'pianó-🎷')
    assert kinds(frames) == [1,0x18,2,5,0x15,0x33,7,0x0d], kinds(frames)
    assert 'pianó-🎷'.encode('utf-16le') in frames[3], frames[3]
    assert struct.unpack_from('<I', frames[5], 40)[0] == 3
    assert [struct.unpack_from('<HHH', frames[5], i) for i in (44,50,56)] == [(65535,i,0) for i in (1,13,127)]
    assert b'read 3 015069' in result and b'read 29 ff' in result and (b'read 0 ' if mode=='stock' else b'read -541478725 ') in result, result
    part = len(header) // 3
    split = data(2, 4, header[:part]) + data(2, 12, header[part:])
    rich = packets((split, data(9,0,b'old') + command(0x1b) + media + command(0x1e)))
    rich[1] = command(0x1b) + rich[1]
    (_,result,_), frames = run(rich, ['r1000','r64','r1'])
    assert kinds(frames).count(0x1b) == 2 and b'read 32 015069ff' in result, (kinds(frames),result)
    for key in good:
        reply, _ = run({**good, key:command(0x1a)})
        assert b'open -' in reply[1], (key,reply)
    for key, record in ((5,command(6,0x80004005)), (5,(command(6)[:6],)), (5,b''),
                        (0x15,data(2,0,b'nosupport'))):
        reply, _ = run({**good,key:record})
        assert b'open -' in reply[1], reply
    for header_data in (data(2,1,header), data(2,8,b'bad')):
        reply, _ = run(packets((header_data,media)))
        assert b'open -' in reply[1], reply
    for payload in (data(4,0,b'x'*33), data(4,0,b''), command(0x20), header_record):
        run(packets((header_record,payload)), ['r1000','r64'])
    complete = packets((data(2,8,real), b''.join(data(4,0,p,i) for i,p in enumerate(chunks)) + command(0x1e)))
    # Stock reports a zero-byte read at natural EOF, which ffurl_read2 retries.
    # Compare real consumers on a continuing stream with a known packet count,
    # then exercise true EOF separately on the checked URL.
    extended = packets((data(2,8,real), b''.join(data(4,0,p,i) for i,p in enumerate(chunks*16))))
    with service(extended) as (url, sent):
        size=len(real)+sum(map(len,chunks))
        copy = capture([build/'ffmpeg','-v','quiet','-probesize','32','-analyzeduration','1',
                        '-f','data','-raw_packet_size',str(size),'-i',url,'-map','0','-frames:d',str(1+len(chunks)),
                        '-c','copy','-f','data','pipe:1'],timeout=10)
    assert copy[0] == 0 and copy[1] == real + b''.join(chunks), (copy[0],len(copy[1]),copy[2])
    rows.append((copy,sent))
    probe = ['-v','quiet','-probesize','32','-analyzeduration','1','-f','asf','-read_intervals','%+#2',
             '-show_entries','packet=pts,size,stream_index','-of','csv=p=0']
    direct = capture([build/'ffprobe',*probe,local],timeout=10)
    with service(extended) as (url,sent):
        remote = capture([build/'ffprobe',*probe,url],timeout=10)
    assert remote == direct and direct[0] == 0 and direct[1], (remote,direct)
    rows.append((remote,sent))
    # A raw callback used to signal EOF with 0. Public AVIO needs AVERROR_EOF.
    rows=[((rc,out.replace(b'read -541478725 \n',b'read 0 \n'),err),wire) for (rc,out,err),wire in rows]
    if mode == 'vive':
        with service(complete) as (url,_):
            copy=capture([build/'ffmpeg','-v','quiet','-f','data','-i',url,'-map','0','-c','copy','-f','data','pipe:1'],timeout=10)
        assert copy==(0,real+b''.join(chunks),b''),(copy[0],len(copy[1]),copy[2])
        # The upstream encoder can overrun its 512-byte command array here.
        longpath='p'*254
        (_,result,_), frames=trace(exe,good,['r0','r1'],longpath)
        assert longpath.encode('utf-16le')+b'\x00\x00' in frames[3] and b'read 0 \nread 1 30' in result
        # Stock frees the session but accidentally returns success for zero streams.
        reply,_=trace(exe,packets((data(2,8,asf(())),media)))
        assert b'open -' in reply[1],reply
    return rows
