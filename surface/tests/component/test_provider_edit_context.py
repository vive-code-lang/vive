"""Inspect the same checked graph and revision with and without context."""
import shutil

from surface.tests.component.test_resource_edits import HERE, ProviderFiles


class ProviderEditContext(ProviderFiles):
    def test_context_adds_the_selected_body_and_its_callers(self):
        plain = self.inspect()
        described = self.inspect(include_context=True)
        self.assertEqual(described.pop('context_status'), 'checked-signatures')
        context = described.pop('context')
        self.assertEqual(plain, described)
        self.assertEqual(context['callers'], ['run'])
        self.assertEqual(list(context['functions']), ['choose'])
        self.assertEqual(context['functions']['choose']['parameters'], [['seed', 'Seed', 'read']])
        self.assertEqual(context['functions']['choose']['body'], described['body'])

    def test_disposal_on_failure_keeps_the_provider_take_visible(self):
        revision = self.inspect('run')['revision']
        self.apply('run', revision, (HERE / 'resource.body').read_text().rstrip())
        selected = self.inspect('run', include_context=True)['context']['functions']
        self.assertIn('Done(seed)?', selected['run']['body'])
        close = 'provider.vive::close_ticket'
        self.assertIn(close, selected['run']['calls'])
        self.assertEqual(selected[close]['parameters'], [['owner', 'provider.Ticket', 'take']])
        self.assertNotIn('unpack', selected[close]['body'])

    def test_unselected_error_prevents_checked_context(self):
        self.path.write_text(self.path.read_text() + '\nfn unused():word => missing\n')
        reply = self.inspect(include_context=True)
        self.assertEqual(reply['context_status'], 'unavailable-surface-check-failed')
        self.assertNotIn('context', reply)
        self.assertIn('missing', reply['diagnostic']['message'])

    def test_imported_signature_keeps_the_local_type_alias(self):
        shutil.copytree(HERE / 'modules', self.root, dirs_exist_ok=True)
        selected = self.inspect(include_context=True)['context']['functions']
        self.assertEqual(set(selected), {'choose', 'units.vive::select'})
        signature = selected['units.vive::select']
        self.assertEqual(signature['parameters'], [['n', 'u.Digit', 'read']])
        self.assertNotIn('step(', signature['body'])
