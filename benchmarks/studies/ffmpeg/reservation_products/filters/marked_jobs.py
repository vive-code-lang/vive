"""Construct source-marked FFmpeg jobs with a separate native output witness."""
import json
from pathlib import Path
import sys

from model import Job

HERE = Path(__file__).resolve().parent


def counters(path):
    return json.loads(path.read_text())


def marked(name,commands,qualification,observe,units,unit,scope='request',output_files=None):
    measured = {role:[sys.executable,HERE/'marked.py',scope[role] if isinstance(scope,dict) else scope,*argv]
                for role,argv in commands.items()}
    return Job(name,measured,observe,units,unit,inner_timer=counters,qualification=qualification,
               output_files=output_files)
