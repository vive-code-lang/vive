"""Build FFplay stream component admission and session lifetime management."""
from pathlib import Path

from play.upstream.archive import player_archive

HERE = Path(__file__).resolve().parent
SESSION_ROOTS = ("play_session_component_close", "play_session_open", "play_session_shutdown")
ROOTS = (*SESSION_ROOTS, "play_component_open")


def library(link, compiler, cc, runtime):
    session = HERE / "session.vive"
    component = HERE / "component.vive"
    filters = HERE.parents[1] / "registered/filters.vive"
    groups = ((session, SESSION_ROOTS, (session,)),
              (component, ("play_component_open",), (component, runtime.parent / "std/ambient_f64.vive")),
              (session, ("play_session_volume",), ()),
              (filters, ("play_session_filter_cleanup",), (filters,)))
    return player_archive(HERE, link, compiler, cc, runtime, "session", groups,
                          procedures={"play_session_filter_cleanup": "play_filter_release"})
