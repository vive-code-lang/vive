"""Build the registered FFplay entry and renderer selection."""
from pathlib import Path
from play.upstream.archive import player_archive

HERE = Path(__file__).resolve().parent
HELP = ("play_help_usage", "play_help_default")
ROOTS = ("play_app_run", *HELP)


def library(link, compiler, cc, runtime):
    source = HERE / "application.vive"
    help_text = HERE / "help.vive"
    groups = ((source, ("play_app_run",), (source,)), (source, ("play_app_sdl_flags",), ()),
              (help_text, HELP, (help_text,)))
    return player_archive(HERE, link, compiler, cc, runtime, "application", groups)
