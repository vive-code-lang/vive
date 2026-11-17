"""Exercise FFmpeg's AMQP registration against a private live RabbitMQ broker."""
import argparse
from contextlib import contextmanager
from pathlib import Path
import select
import subprocess
import sys
import tempfile
import time
from urllib.parse import urlsplit, urlunsplit
import uuid

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[2]))
from avformat.protocols.check import observer,verify_callbacks
from avformat.protocols.amqp.build import ROOTS


def safe_capture(args,**options):
    result=subprocess.run(args,stdout=subprocess.PIPE,stderr=subprocess.PIPE,**options)
    if result.returncode:
        raise AssertionError(('process failed',Path(args[0]).name,result.returncode))
    return result.stdout


def url_file(work,label,url):
    p=work/(label+'.private')
    p.write_text(url+'\n')
    p.chmod(0o600)
    return p


def line(process, stream):
    if not select.select([stream],[],[],6)[0]:
        raise AssertionError(('missing observer output',process.poll()))
    return stream.readline().decode().rstrip('\n')


@contextmanager
def consumer(exe,file,key,count,width,exchange='amq.direct'):
    with subprocess.Popen([exe,file,'read',exchange,key,str(count),str(width)],stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE,stderr=subprocess.PIPE,bufsize=0) as p:
        try:
            status=line(p,p.stdout)
            yield p,status
        finally:
            if p.poll() is None:
                p.kill()


def take(p):
    p.stdin.write(b'\n');p.stdin.flush()
    result=line(p,p.stdout).split()
    n=int(result[1])
    return n,bytes(int(c,16) for c in result[2:])


def receive_cli(binary, url, exchange, key, publish):
    payload=bytes(range(256))
    cmd=[binary,'-nostdin','-v','quiet','-analyzeduration','1','-probesize','32','-f','data',
         '-raw_packet_size',str(len(payload)),'-routing_key',key,'-i',url,
         '-map','0','-frames:d','1','-c','copy','-f','data','pipe:1']
    with subprocess.Popen(cmd,stdout=subprocess.PIPE,stderr=subprocess.PIPE) as process:
        try:
            deadline=time.monotonic()+8
            while process.poll() is None and time.monotonic()<deadline:
                publish(exchange,key,payload)
                time.sleep(.025)
            if process.poll() is None:
                raise AssertionError('FFmpeg did not finish reading the first AMQP data packet')
            out,_=process.communicate()
            assert process.returncode==0 and out==payload,(process.returncode,len(out))
        finally:
            if process.poll() is None:
                process.kill()

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('build',type=Path);parser.add_argument('--cc',default='clang')
    parser.add_argument('--url-file',required=True,type=Path,help='owner-readable file containing an AMQP URL')
    args=parser.parse_args()
    import pika
    build=args.build.resolve()
    verify_callbacks(build,{'libamqp':ROOTS})
    url=args.url_file.read_text().strip()
    parts=urlsplit(url)
    with tempfile.TemporaryDirectory() as scratch:
        work=Path(scratch)
        connection=pika.BlockingConnection(pika.URLParameters(url))
        try:
            for mode in ('stock','vive'):
                exe=observer(build/mode,work/mode,build/'link',args.cc,HERE/'observe.c')
                exchange='amq.direct';key='vive-fixture-'+uuid.uuid4().hex
                channel=connection.channel()
                queue=channel.queue_declare('',exclusive=True,auto_delete=True).method.queue
                channel.queue_bind(queue,exchange,key)
                for delivery in (1,2):
                    output=safe_capture([exe,args.url_file,'write',exchange,key,str(delivery),'publisher'],timeout=7)
                    assert output==b'open 0\nwrite 9\nclose 0\n',(mode,output)
                    method,props,body=channel.basic_get(queue,auto_ack=True)
                    assert method.routing_key==key and method.exchange==exchange
                    assert (props.delivery_mode,props.content_type,body)==(delivery,'octet/stream',b'publisher')
                # The reader is open before deliveries are published. A batch
                # commonly crosses the socket in one read. Stock can time out
                # until new traffic arrives; the checked reader returns every
                # message already buffered by rabbitmq-c.
                with consumer(exe,args.url_file,key,5,4) as (p,opened):
                    assert opened=='open 0',opened
                    channel.basic_publish(exchange,key+'.other',b'wrong')
                    assert take(p)[0]<0
                    expected=[b'abcdef',b'\x00\xff',b'',b'last']
                    for payload in expected: channel.basic_publish(exchange,key,payload)
                    pending=iter(expected)
                    target=next(pending)
                    for i in range(len(expected)):
                        n,data=take(p)
                        if mode=='stock' and n<0:
                            channel.basic_publish(exchange,key,b'pulse')
                            continue
                        assert (n,data)==(min(4,len(target)),target[:4]),(mode,n,data)
                        target=next(pending,None)
                    if mode=='vive': assert target is None
                    assert line(p,p.stdout)=='close 0'
                    assert p.wait(timeout=5)==0
                if mode=='vive':
                    # Both messages arrive before reading, with no later
                    # publisher traffic to wake the second read.
                    with consumer(exe,args.url_file,key,2,8) as (p,opened):
                        assert opened=='open 0'
                        channel.basic_publish(exchange,key,b'first')
                        channel.basic_publish(exchange,key,b'second')
                        assert take(p)==(5,b'first')
                        assert take(p)==(6,b'second')
                        assert line(p,p.stdout)=='close 0' and p.wait(timeout=5)==0

                # Real FFmpeg sends the complete encoded data packet through
                # the registered muxer output, observed by an independent client.
                mux_queue=channel.queue_declare('',exclusive=True,auto_delete=True).method.queue
                channel.queue_bind(mux_queue,exchange,key+'.mux')
                payload=bytes(range(251))*3
                cli=[build/mode/'ffmpeg','-nostdin','-v','quiet','-f','data','-i','pipe:0','-map','0','-c','copy',
                     '-f','data','-routing_key',key+'.mux','-delivery_mode','2',url]
                safe_capture(cli,input=payload,timeout=7)
                _,props,body=channel.basic_get(mux_queue,auto_ack=True)
                assert props and props.content_type=='octet/stream' and props.delivery_mode==2 and body==payload, (mode, len(body or b''))
                channel.queue_delete(mux_queue)
                with consumer(exe,args.url_file,key,0,1,exchange='vive.nonexistent.'+key) as (p,opened):
                    assert opened.startswith('open -') and p.wait(timeout=5)==0
                wrong_path=urlunsplit((parts.scheme,parts.netloc,'/nonexistent-'+key,'',''))
                wrong=url_file(work,'missing-vhost',wrong_path)
                assert safe_capture([exe,wrong,'write',exchange,key,'2','x'],timeout=7).startswith(b'open -')
                receive_cli(build/mode/'ffmpeg',url,exchange,key+'-demux',channel.basic_publish)
                channel.queue_delete(queue); channel.close()
                print(mode,'RabbitMQ routing, content type, both delivery modes, filtering, truncation, empty body, CLI input/output and open failures verified.',flush=True)
        finally:
            connection.close()


if __name__=='__main__': main()
