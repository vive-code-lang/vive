"""Build synthetic Core declarations from independent frame conditions."""


def nominal(name):
    return dict(kind='nominal', name=name, arguments=[])


def formal(name, ty, occupied):
    entry, ok, err = occupied
    return dict(name=name, ty=ty, loanFrom=None, entry=entry, ok=ok, err=err)


def procedure(name, formals, params=()):
    return dict(name=name, params=list(params), keyParams=[], orderParams=[], formals=formals)
