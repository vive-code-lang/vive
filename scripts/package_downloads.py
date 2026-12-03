"""Create local download ZIPs from committed assets using only the standard library."""
from pathlib import Path
import hashlib
import zipfile

ROOT=Path(__file__).resolve().parents[1]


def package_downloads(root=ROOT):
    for directory,filename in [('assets/brand','vive-brand-kit.zip'),('assets/mascots/round-01','vive-mascot-concepts-round-01.zip'),('assets/mascots','vive-mascot-studio.zip')]:
        source=root/directory
        if not source.exists():continue
        destination=source/filename
        with zipfile.ZipFile(destination,'w',zipfile.ZIP_DEFLATED,compresslevel=9) as archive:
            for name in ('LICENSE', 'NOTICE'):
                info=zipfile.ZipInfo(filename[:-4]+'/'+name,date_time=(2026,10,25,0,0,0))
                info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o644<<16
                archive.writestr(info,(root/name).read_bytes())
            for path in sorted(source.rglob('*')):
                if not path.is_file() or path.suffix=='.zip':continue
                info=zipfile.ZipInfo(filename[:-4]+'/'+str(path.relative_to(source)),date_time=(2026,10,25,0,0,0))
                info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o644<<16
                archive.writestr(info,path.read_bytes())
        if source.name=='brand':
            (root/'assets/vive-brand-kit.sha256').write_text(hashlib.sha256(destination.read_bytes()).hexdigest()+'  brand/vive-brand-kit.zip\n')


if __name__=='__main__':package_downloads()
