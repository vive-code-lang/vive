"""Internal E05 body publication; c is trusted prepared host state."""
from pathlib import Path
import stat

PUBLIC = 'surface/authoring/resources/maintenance/'
BEFORE = {'surface': 'adb5afc0000102f213ec1c3a75bde0649f2e8ca4',
          'core': '3584770d0755749ec1e9fc6cb5b2ab3c286901a3'}
HEAD = {'surface': b'relay(edit h:Reader) -> Result[Total,Code] ',
        'core': b'private proc relay in h:Reader tag?:word payload?:word ok h tag payload err h\n'}
OLD = {'surface': b'{\n  return Ok(0);\n}',
       'core': b'  set tag 0\n  set payload 0\n  return ok\n'}


class Refused(Exception):
    def __init__(self, stage, detail):
        self.stage, self.detail = stage, detail
        super().__init__(stage)


def response_body(raw, language):
    """Only one optional exact outer fence; preserve body bytes/CRLF otherwise."""
    if language not in BEFORE or type(raw) is not bytes or not 0 < len(raw) <= 65536:
        raise Refused('response-form', {'reason': 'language/bytes/limit'})
    try:
        raw.decode('utf-8')
    except UnicodeError as error:
        raise Refused('response-form', {'reason': 'UTF8'}) from error
    if b'\0' in raw:
        raise Refused('response-form', {'reason': 'NUL'})
    lines = raw.splitlines(keepends=True)
    tags = (b'```', b'```text', b'```vive', ('```'+language).encode())
    if lines[0].rstrip(b'\r\n') in tags:
        if len(lines) < 3 or lines[-1].rstrip(b'\r\n') != b'```':
            raise Refused('response-form', {'reason': 'incomplete outer fence'})
        raw = b''.join(lines[1:-1])
    if not raw.strip():
        raise Refused('response-form', {'reason': 'empty body'})
    # Only Core's fixed terminal end requires a separating LF. Record this
    # transport delimiter explicitly; no body/header extraction or repair.
    separator = b'\n' if language == 'core' and not raw.endswith(b'\n') else b''
    return raw, separator


def publish_prepared(c, language, candidate, raw_reply, before_snapshot):
    """Return a fresh candidate snapshot for unchanged grader.grade_prepared.

    Root supplies c.body_edit from exact Git-bound surface/tools/edit.py and
    c.body_inspector at the promoted Git-bound BodyBoundary.lean. Neither is
    candidate/request-supplied authority. No native/Reference work occurs here.
    """
    need, same = c.grader.need, c.grader.same
    need(getattr(c, 'grading_profile', 'e05') == 'e05', 'E05 body adapter only')
    need(language in BEFORE, 'unknown host language')
    candidate = Path(candidate)
    need(candidate.is_relative_to(c.root/'.local'), 'candidate outside owned task')
    need(candidate.parent == c.provider.parent, 'provider must be adjacent')
    same(c.grader.snapshot_candidate(candidate), before_snapshot, 'before snapshot stale')
    before = candidate.read_bytes()
    same(c.grader.blob(before), BEFORE[language], 'not frozen E05 before client')
    provider_snapshot = c.grader.snapshot_candidate(c.provider)
    same(provider_snapshot['blob'], c.grader.PROVIDER, 'not fixed typed Reader')
    marker = HEAD[language]+OLD[language]
    need(before.count(marker) == 1, 'frozen relay selection not unique')
    start = before.index(marker)+len(HEAD[language]); end = start+len(OLD[language])
    prefix, suffix = before[:start], before[end:]
    need(Path(c.body_edit.__file__).resolve() == c.root/'surface/tools/edit.py', 'wrong publication helper')
    inspector = c.root/PUBLIC/'BodyBoundary.lean'
    need(Path(c.body_inspector).resolve() == inspector, 'wrong actual-parser inspector')
    for path in (PUBLIC+'body.py', PUBLIC+'BodyBoundary.lean', 'surface/tools/edit.py',
                 'surface/tools/resource_edit.py', 'surface/tools/provider_snapshot.py',
                 'core/Vive/Source/Module.lean', 'core/Vive/Source/Signature.lean'):
        c.r.bind(c.r.args.source_revision, path)
    out = c.r.out/'body-publication'; out.mkdir()
    record = dict(schema='E05-one-body-publication/1', language=language, target='relay',
                  status='preparing', before=before_snapshot, provider=provider_snapshot,
                  commands=[], source_only_revision=c.grader.blob(before),
                  limits='Ordinary tools and actual Source parser; no new public edit/facts authority or static parity.')
    c.r.data['body_publication'] = record; c.r.save()
    expected_snapshot = before_snapshot; fixed = {}

    def retain(name, raw, role):
        path = out/name
        with path.open('xb') as stream:
            stream.write(raw)
        path.chmod(0o640)
        fixed[path] = c.grader.snapshot_candidate(path)
        record.setdefault('files', []).append(dict(role=role, **fixed[path])); c.r.save()
        return path

    def guard(label):
        c.r.guard(label)
        same(c.grader.snapshot_candidate(candidate), expected_snapshot, 'candidate changed outside publication')
        same(c.grader.snapshot_candidate(c.provider), provider_snapshot, 'provider changed')
        for path, snap in fixed.items():
            same(c.grader.snapshot_candidate(path), snap, 'publication evidence changed')

    def save_stream(name, raw):
        path = out/name
        with path.open('xb') as handle:
            handle.write(raw)
        return dict(path=str(path), bytes=len(raw), blob=c.grader.blob(raw))

    def run(label, argv, publication=False):
        nonlocal expected_snapshot
        guard('before:body-'+label)
        row = dict(label='body-'+label, kind='body-publication', argv=list(map(str, argv)),
                   cwd=str(c.root/'core'), environment=c.environment, timeout=120, outcome='attempted')
        row['launcher_argv'] = [c.tools['python'], '-B', str(c.root/c.focus.POSITIVE), '--_exec', *row['argv']]
        record['commands'].append(row); c.r.data['commands'].append(row); c.r.save()
        try:
            done = c.process.run_process(row['launcher_argv'], cwd=c.root/'core',
                                         env=c.environment, timeout=120, binary=True)
        except BaseException as error:
            row['outcome'] = type(error).__name__
            for key in ('stdout', 'stderr'):
                raw = getattr(error, key, b'') or b''
                row[key] = save_stream(label+'-'+key+'.bin', raw)
            c.r.save(); raise
        row.update(outcome='completed', returncode=done.returncode)
        for key, raw in (('stdout', done.stdout), ('stderr', done.stderr)):
            row[key] = save_stream(label+'-'+key+'.bin', raw)
        # Only this explicit CLI apply may intentionally replace Source. A
        # successful process must have written our exact prepared bytes before
        # its new inode/ctime can become the expected snapshot.
        if publication and done.returncode == 0:
            need(candidate.read_bytes() == proposed, 'Source apply wrote unexpected bytes')
            expected_snapshot = c.grader.snapshot_candidate(candidate)
        c.r.save(); guard('after:body-'+label)
        return done

    def success(done, label):
        need(done.returncode == 0 and done.stderr == b'', 'body infrastructure failure: '+label)
        return done.stdout

    try:
        guard('body-initial')
        # Raw replies are charged and retained even when response normalization refuses.
        if type(raw_reply) is bytes:
            path = out/'reply.bin'
            with path.open('xb') as stream:
                stream.write(raw_reply)
            record['raw_reply'] = dict(path=str(path), bytes=len(raw_reply), blob=c.grader.blob(raw_reply))
        body, separator = response_body(raw_reply, language)
        body_file = retain('body.utf8', body, 'normalized-response-body')
        proposed = prefix+body+separator+suffix
        if len(proposed) > 65536:
            raise Refused('response-form', {'reason': 'assembled-source-limit'})
        record.update(core_separator_bytes=len(separator), proposed_blob=c.grader.blob(proposed),
                      prefix_blob=c.grader.blob(prefix), suffix_blob=c.grader.blob(suffix))
        c.r.save()
        if language == 'surface':
            common = [candidate, '--entry', 'relay', '--core-library', c.provider,
                      '--core-query', 'compiled', '--lake', c.tools['lake']]
            inspected = c.rt.decode(success(run('inspect', [c.tools['python'], '-B', c.root/'surface/vive',
                                             'edit', 'inspect', *common]), 'inspect'))
            same(inspected['body'], OLD[language].decode(), 'editor selected wrong body')
            same(inspected['validation'], 'surface-check-passed', 'frozen before not admitted')
            same(inspected['core_admission'], 'not-run', 'Source inspection overclaimed')
            record['inspection'] = inspected; c.r.save()
            done = run('apply', [c.tools['python'], '-B', c.root/'surface/vive', 'edit', 'apply', *common,
                                 '--expect', inspected['revision'], '--body-file', body_file], publication=True)
            if done.returncode == 2:
                need(candidate.read_bytes() == before, 'refused Source edit wrote source')
                value = c.rt.decode(done.stderr.decode())
                need(done.stdout == b'' and value.get('status') == 'rejected', 'Source tool failure is not a body refusal')
                raise Refused('surface-edit', value)
            applied = c.rt.decode(success(done, 'apply'))
            same([applied[k] for k in ('status', 'validation', 'core_admission')],
                 ['applied', 'surface-check-passed', 'not-run'], 'unclassified Source publication')
            record['publication'] = applied
        else:
            # The actual parser checks a root only and follows no offered import.
            # It MUST precede Core admission, which may load imports.
            stage = candidate.parent/'body-proposed.vive'
            need(not stage.exists() and not stage.is_symlink(), 'preexisting staged Core')
            with stage.open('xb') as stream:
                stream.write(proposed)
            stage.chmod(0o640); fixed[stage] = c.grader.snapshot_candidate(stage)
            parsed = run('boundary', [c.tools['lake'], 'env', c.tools['lean'], '--run', inspector,
                                      candidate, stage, body_file])
            if parsed.returncode == 2 and parsed.stdout == b'' and parsed.stderr.startswith(b'E_BODY_SCOPE: '):
                raise Refused('Core-body-scope', {'diagnostic': parsed.stderr.decode()})
            value = c.rt.decode(success(parsed, 'boundary'))
            same({k:value[k] for k in ('schema', 'procedures', 'declarations', 'target',
                                      'isolated_body', 'nonselected_bodies_unchanged')},
                 dict(schema='E05-Core-body-boundary/1', procedures=['settle','relay','idle','run'],
                      declarations=5, target='relay', isolated_body=True,
                      nonselected_bodies_unchanged=True), 'unexpected actual parsed structure')
            record['parsed_structure'] = value; c.r.save()
            checked = run('Core-check', [c.core/'vive', 'check', stage])
            if checked.returncode == 1 and checked.stderr and checked.stdout == b'':
                raise Refused('Core-admission', {'diagnostic': checked.stderr.decode()})
            need(success(checked, 'Core-check').startswith(b'checked '), 'missing actual Core admission')
            with c.body_edit.edit_lock():
                guard('Core-before-publish'); info = candidate.lstat()
                record['publication'] = c.body_edit.publish(candidate, proposed, info,
                                                             lambda: guard('Core-final-prepublication'))
        # This is the only intended input mutation; update the snapshot before
        # the final guard, then hand that explicit snapshot to the general grader.
        expected_snapshot = c.grader.snapshot_candidate(candidate)
        need(candidate.read_bytes() == proposed, 'publication differs from exact prefix/body/suffix assembly')
        need(stat.S_IMODE(expected_snapshot['identity'][5]) == stat.S_IMODE(before_snapshot['identity'][5]),
             'publication changed source mode')
        need(expected_snapshot['identity'][:2] != before_snapshot['identity'][:2], 'publication was not atomic replacement')
        record.update(status='published-body-awaiting-general-grade', after=expected_snapshot)
        need(record['publication'].get('durability') == 'fsync-completed', 'publication durability unconfirmed')
        guard('body-final'); c.r.save()
        return expected_snapshot
    except Refused as error:
        need(candidate.read_bytes() == before, 'body refusal wrote source')
        guard('body-refusal-final')
        record.update(status='rejected-body-publication', refusal=dict(stage=error.stage, detail=error.detail))
        c.r.save(); raise
    except BaseException as error:
        record.update(status='failed-body-publication', failure=dict(type=type(error).__name__, message=str(error)))
        c.r.save(); raise
