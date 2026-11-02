"""Link a registered AVCodec caller using the original port's configured FFprobe recipe."""
import importlib.util

from reservation_products.sdk import command


def link(project, sdk, source, dest, log, objects=(), archives=(), flags=()):
    file = project/'ports/ffmpeg/upstream/avclient.py'
    spec = importlib.util.spec_from_file_location('registered_ffmpeg_avclient',file)
    original = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(original)
    argv = original.client_link(sdk)
    argv[1:1] = [*flags,'-I',sdk,'-I',sdk/'src',source,*objects,*archives]
    argv[argv.index('-o')+1] = dest
    command(argv,sdk,log)
