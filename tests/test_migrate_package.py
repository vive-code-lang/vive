from pathlib import Path
import tomllib
import unittest

from scripts.migrate491.edits import Source
from scripts.migrate491.packages import manifest


class PackageMigration(unittest.TestCase):
    def test_mixed_module_keeps_source_order_and_grant_origin(self):
        text = r'''["package"]
description = """
[package]
sources = "base"
"""
sources = "base"
'templates' = ["base.vive", "templates.vive"]
[[ "module" ]]
name = "codec"
surface = ["policy.vive"]
"\u0063ore" = [
  "read.vive",
  "client].vive",
]
[dependencies]
std = {modules = ["std.utf8", "utf8", "native/crc32"]}
[native]
trust = ["asm:std@1/native/crc32.vive"]
'''
        src = Source(Path("vive.toml"), text)
        manifest(src)
        data = tomllib.loads(src.apply())
        self.assertFalse(src.issues)
        self.assertEqual(data["package"]["sources"], ["base.vive", "templates.vive"])
        self.assertEqual(data["module"][0]["sources"], ["read.vive", "client].vive", "policy.vive"])
        self.assertEqual(data["dependencies"]["std"]["modules"], ["utf8", "native.crc32"])
        original = tomllib.loads(text)
        self.assertEqual(data["package"]["description"], original["package"]["description"])
        self.assertEqual(data["native"], original["native"])
