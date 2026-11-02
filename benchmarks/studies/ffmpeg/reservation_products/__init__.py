"""Load bounded product studies recovered from the original FFmpeg workdirs."""
from dataclasses import dataclass
import importlib.util
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent


@dataclass(frozen=True)
class Study:
    directory: Path
    manifest: dict

    @property
    def id(self):
        return self.manifest['id']

    def source(self, sources, role):
        base = Path(sources)/'reservation-products'
        spec = self.manifest['sources'][role]
        if 'shared' in spec:
            return base/'shared'/spec['shared']
        return base/'issuers'/spec['issuer'] if 'issuer' in spec else base/self.id/role

    def output(self, cache):
        return Path(cache)/'historical/reservation-products'/self.id

    def exe(self, products, arm):
        path = self.output(products.cache)/self.manifest['arms'][arm]
        return products.exe(arm,path.relative_to(products.cache))

    def input(self, products, name):
        """Use an explicit --input override or a fixture retained by this family."""
        if name in products.inputs:
            return products.inputs[name]
        return self.directory/self.manifest['inputs'][name]

    def driver(self):
        name = 'vive_ffmpeg_reservation_'+self.id.replace('-','_')
        spec = importlib.util.spec_from_file_location(name,self.directory/'driver.py',
                                                      submodule_search_locations=[str(self.directory)])
        driver = importlib.util.module_from_spec(spec)
        sys.modules[name] = driver
        spec.loader.exec_module(driver)
        return driver

    def jobs(self, products, work):
        defaults = self.manifest.get('default_jobs',()) if not products.requested_jobs and not products.all_jobs else ()
        products.requested_jobs.update(defaults)
        jobs = self.driver().jobs(self,products,work)
        if defaults:
            jobs = [job for job in jobs if job.name in defaults]
            missing = set(defaults)-{job.name for job in jobs}
            if missing:
                raise ValueError(f'{self.id} has unknown default jobs: {sorted(missing)}')
        return jobs, self.manifest['scope']


def studies():
    result={}
    for path in sorted(HERE.glob('*/*/study.json')):
        study = Study(path.parent,json.loads(path.read_text()))
        if study.id in result:
            raise ValueError(f'duplicate reservation family {study.id}: {result[study.id].directory}, {path.parent}')
        result[study.id]=study
    return result


def recipes():
    return {'port-'+name:study.jobs for name,study in studies().items()}
