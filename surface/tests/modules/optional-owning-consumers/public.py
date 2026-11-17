"""Explicit public facade for the same checked Delivery contract."""


def expose(source):
    for old,new in [
        ('domain Mode =','pub domain Mode ='),
        ('domain Value =','pub domain Value ='),
        ('domain Code =','pub domain Code ='),
        ('resource Ticket using','pub resource Ticket using'),
        ('sum Delivery {','pub sum Delivery {'),
        ('issue(mode:Mode, number:Value) -> Delivery;',
         'issue(mode:Mode, number:Value) -> Delivery = issue;'),
        ('settle(take ticket:Ticket) -> Result[Value,Code];',
         'settle(take ticket:Ticket) -> Result[Value,Code] = settle;'),
        ('\nfinish(', '\npub finish('),
    ]:
        if source.count(old)!=1:raise ValueError('one public facade anchor required: '+old)
        source=source.replace(old,new,1)
    return source
