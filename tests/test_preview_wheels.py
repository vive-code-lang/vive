import base64
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from zipfile import ZipFile, ZipInfo

from scripts.check_preview_wheels import review


class PreviewWheels(unittest.TestCase):
    def setUp(self):
        scratch = TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.revision = 'a' * 40
        self.version = '1.0.0.dev523+g' + self.revision
        self.target = 'linux_x86_64'
        self.path = Path(scratch.name) / f'vive_compiler-{self.version}-py3-none-{self.target}.whl'
        self.info = f'vive_compiler-{self.version}.dist-info/'
        self.notices = {'LICENSE': b'license', 'NOTICE': b'notice'}
        self.contents = {
            'vive/revision': (self.revision + '\n').encode(),
            'vive/version': (self.version + '\n').encode(),
            'vive/compiler-release': b'1.0.0\n',
            'vive/libexec/vive/bin/compiler': b'compiler',
            self.info + 'METADATA': f'Name: vive-compiler\nVersion: {self.version}\n'.encode(),
            self.info + 'WHEEL': b'Tag: py3-none-linux_x86_64\n',
            self.info + 'licenses/lean/LICENSE': b'lean',
            self.info + 'licenses/lean/LICENSES': b'third-party',
            **{self.info + 'licenses/' + name: text for name, text in self.notices.items()},
        }

    def build(self, *, replace=None, omit=None):
        record = self.info + 'RECORD'
        rows = []
        with ZipFile(self.path, 'w') as archive:
            for name, body in self.contents.items():
                member = ZipInfo(name)
                member.external_attr = (0o100755 if name.endswith('/compiler') else 0o100644) << 16
                archive.writestr(member, (replace or {}).get(name, body))
                if name != omit:
                    digest = base64.urlsafe_b64encode(sha256(body).digest()).rstrip(b'=').decode()
                    rows.append(f'{name},sha256={digest},{len(body)}\n')
            archive.writestr(record, ''.join(rows) + f'{record},,\n')

    def verify(self):
        return review(self.path, self.target, self.version, self.revision, '1.0.0', self.notices)

    def test_file_digest_requires_complete_and_current_record(self):
        self.build()
        self.assertEqual(self.verify(), sha256(self.path.read_bytes()).hexdigest())
        compiler = 'vive/libexec/vive/bin/compiler'
        self.build(replace={compiler: b'modified'})
        with self.assertRaisesRegex(ValueError, 'wrong digest'):
            self.verify()
        self.build(omit=compiler)
        with self.assertRaisesRegex(ValueError, 'missing RECORD'):
            self.verify()

    def test_internally_consistent_wrong_builds_are_not_the_candidate(self):
        for name, bad, reason in [
            ('vive/revision', b'b' * 40 + b'\n', 'SDK revision'),
            ('vive/compiler-release', b'1.0.1\n', 'SDK compiler-release'),
            (self.info + 'METADATA', b'Name: vive-compiler\nVersion: 1.0.0\n', 'distribution identity'),
            (self.info + 'WHEEL', b'Tag: py3-none-linux_aarch64\n', 'platform tag'),
            (self.info + 'licenses/NOTICE', b'old notice', 'wrong NOTICE'),
            (self.info + 'licenses/lean/LICENSES', b'', 'empty Lean LICENSES'),
        ]:
            with self.subTest(name=name):
                original = self.contents[name]
                self.contents[name] = bad
                self.build()
                with self.assertRaisesRegex(ValueError, reason):
                    self.verify()
                self.contents[name] = original
