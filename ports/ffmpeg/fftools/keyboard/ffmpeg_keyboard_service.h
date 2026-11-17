/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_ffmpeg_keyboard.h"

typedef struct FFKeyboardCommand {
    char line[4096], target[64], command[256], argument[256];
    OutputStream *output;
    double time;
} FFKeyboardCommand;

static FFKeyboardCommand *ffkey(uint64_t job) { return (FFKeyboardCommand *)(uintptr_t)job; }

bool ffkey_read(uint64_t *key)
{
    *key = (int64_t)read_key();
    return true;
}

bool ffkey_log(uint64_t higher)
{
    av_log_set_level(av_log_get_level() + (higher ? 10 : -10));
    return true;
}

bool ffkey_message(uint64_t help)
{
    if (help) {
        fprintf(stderr, "key    function\n"
                        "?      show this help\n"
                        "+      increase verbosity\n"
                        "-      decrease verbosity\n"
                        "c      Send command to first matching filter supporting it\n"
                        "C      Send/Queue command to all matching filters\n"
                        "h      dump packets/hex press to cycle through the 3 states\n"
                        "q      quit\n"
                        "s      Show QP histogram\n");
    } else {
        av_log(NULL, AV_LOG_INFO, "\n\n[q] command received. Exiting.\n\n");
    }
    return true;
}

bool ffkey_start(uint64_t job)
{
    ffkey(job)->argument[0] = 0;
    ffkey(job)->output = NULL;
    fprintf(stderr, "\nEnter command: <target>|all <time>|-1 <command>[ <argument>]\n");
    set_tty_echo(1);
    return true;
}

bool ffkey_byte(uint64_t job, uint64_t i, uint64_t key) { ffkey(job)->line[i] = (char)key; return true; }

bool ffkey_end(uint64_t job, uint64_t size)
{
    ffkey(job)->line[size] = 0;
    set_tty_echo(0);
    fprintf(stderr, "\n");
    return true;
}

bool ffkey_parse(uint64_t job, uint64_t *count)
{
    FFKeyboardCommand *c = ffkey(job);
    *count = (int64_t)sscanf(c->line, "%63[^ ] %lf %255[^ ] %255[^\n]", c->target, &c->time,
                             c->command, c->argument);
    return true;
}

bool ffkey_parsed(uint64_t job, uint64_t valid, uint64_t count)
{
    FFKeyboardCommand *c = ffkey(job);
    if (valid)
        av_log(NULL, AV_LOG_DEBUG, "Processing command target:%s time:%f command:%s arg:%s",
               c->target, c->time, c->command, c->argument);
    else
        av_log(NULL, AV_LOG_ERROR, "Parse error, at least 3 arguments were expected, only %d given in string '%s'\n",
               (int)count, c->line);
    return true;
}

bool ffkey_output(uint64_t job, uint64_t *more, uint64_t *graph)
{
    FFKeyboardCommand *c = ffkey(job);
    c->output = ost_iter(c->output);
    *more = !!c->output;
    *graph = c->output ? (uintptr_t)c->output->fg_simple : 0;
    return true;
}

bool ffkey_graph(uint64_t index, uint64_t *graph) { *graph = (uintptr_t)filtergraphs[index]; return true; }

bool ffkey_send(uint64_t job, uint64_t graph, uint64_t all)
{
    FFKeyboardCommand *c = ffkey(job);
    fg_send_command((FilterGraph *)(uintptr_t)graph, c->time, c->target, c->command, c->argument, !!all);
    return true;
}
