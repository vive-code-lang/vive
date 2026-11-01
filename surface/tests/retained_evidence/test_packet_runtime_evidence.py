"""Packet/header counts cannot substitute for complete independent byte comparisons."""
from copy import deepcopy
import importlib
import json
from pathlib import Path
import unittest

evidence=importlib.import_module('surface.tests.libraries.borrowed-bytes.av1.packet.evidence')
RESULTS=Path(__file__).resolve().parents[3]/'docs/research/results/borrowed-byte-calls'


class PacketRuntimeEvidence(unittest.TestCase):
    def test_matched_header_archives_and_actual_registered_packet_loop_qualify(self):
        evidence.validate_library(json.loads((RESULTS/'packet-library.json').read_text()))
        evidence.validate(json.loads((RESULTS/'packet-runtime.json').read_text()))

    def test_packet_provenance_profiles_payloads_metadata_calls_and_equality_cannot_be_forged(self):
        raw=json.loads((RESULTS/'packet-runtime.json').read_text())
        for defect in ('run','command','duplicate','build','pin','digest','hash','exact','calls','trap','records','normal'):
            data=deepcopy(raw)
            source=next(r for r in data['runs'] if r['profile']=='surface')
            if defect=='run':data['runs'].pop()
            elif defect=='command':data['commands'].pop()
            elif defect=='duplicate':data['runs'].append(deepcopy(source))
            elif defect=='build':data['builds'][0]['commands'][0]['argv'].remove('--disable-autodetect')
            elif defect=='pin':next(s for s in data['sources'] if s['distribution']=='git')['git_commit']='0'*40
            elif defect=='digest':source['observed']['digest']+=1
            elif defect=='hash':source['record_sha256']='0'*64
            elif defect=='exact':source['exact_stock_record']=False
            elif defect=='calls':source['stats']['calls']=0
            elif defect=='trap':source['stats']['traps']=1
            elif defect=='records':source['observed']['recorded_bytes']-=72
            else:data['normal_admission']=True
            with self.subTest(defect=defect),self.assertRaises((AssertionError,KeyError)):
                evidence.validate(data)

    def test_header_only_preflight_is_not_packet_execution_or_a_source_bypass(self):
        raw=json.loads((RESULTS/'packet-library.json').read_text())
        for defect in ('packet','profile','bridge','count'):
            data=deepcopy(raw)
            if defect=='packet':data['packet_execution']=True
            elif defect=='profile':data['surface']['normal_admission']=True
            elif defect=='bridge':next(c for c in data['commands'] if c['label']=='surface-bridge')['argv'].remove('-DVIVE_SURFACE_PACKET')
            else:data['headers'][0]['stats']['calls']=0
            with self.subTest(defect=defect),self.assertRaises((AssertionError,KeyError)):
                evidence.validate_library(data)


if __name__=='__main__':unittest.main()
