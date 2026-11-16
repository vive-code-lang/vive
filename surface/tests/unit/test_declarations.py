"""Selecting checked metadata preserves dependencies and independent copies."""
from copy import deepcopy
import unittest

from surface.tools.core_declarations import select_declarations


class DeclarationSelection(unittest.TestCase):
    def setUp(self):
        ticket = {'kind': 'nominal', 'name': 'Ticket'}
        self.interface = {
            'procedures': [
                {'name': 'client', 'formals': []},
                {'name': 'try_consume', 'formals': [{'ty': ticket, 'entry': True}]},
            ],
            'nominals': [{'name': 'Ticket'}, {'name': 'Secret'}],
        }

    def test_transitive_cycles_and_unknown_metadata_survive(self):
        query = deepcopy(self.interface)
        ticket = next(n for n in query['nominals'] if n['name']=='Ticket')
        secret = next(n for n in query['nominals'] if n['name']=='Secret')
        ticket['future_dependency'] = {'kind':'nominal','name':'Secret','arguments':[]}
        secret['future_dependency'] = {'kind':'nominal','name':'Ticket','arguments':[]}
        query['future_envelope'] = {'detail':[3,1,None], 'type':{'kind':'nominal','name':'Secret'}}
        proc = next(p for p in query['procedures'] if p['name']=='try_consume')
        proc['future_contract'] = {'fault':'unspecified'}
        proc['formals'][0]['future_position'] = None
        snapshot = deepcopy(query)
        result = select_declarations(query,['try_consume'])
        self.assertEqual(result['nominals'],query['nominals'])
        self.assertEqual(result['future_envelope'],query['future_envelope'])
        self.assertEqual(result['procedures'],[proc])
        self.assertEqual(query,snapshot)
        result['procedures'][0]['formals'][0]['entry'] = False
        self.assertEqual(query,snapshot)
        # A retained envelope reference matters even for a scalar-only selection.
        self.assertEqual(select_declarations(query,['client'])['nominals'],query['nominals'])

    def test_missing_ambiguous_or_malformed_facts_fail_closed(self):
        for mutation in ('missing','duplicate-type','duplicate-procedure','bad-reference'):
            query=deepcopy(self.interface)
            if mutation=='missing': query['nominals']=[]
            elif mutation=='duplicate-type': query['nominals'].append(query['nominals'][0])
            elif mutation=='duplicate-procedure': query['procedures'].append(query['procedures'][0])
            else: query['future']={'kind':'nominal','name':False}
            with self.subTest(mutation=mutation),self.assertRaises(ValueError):
                select_declarations(query,['try_consume'])
        for names in ([], [''], ['client','client'], ['helper'], 'client', [False]):
            with self.subTest(names=names),self.assertRaises(ValueError):
                select_declarations(self.interface,names)
