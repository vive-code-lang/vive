/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included beside the FFmpeg 8.1.1 option registry and its native setters. */
#include "vive_ffmpeg_configure.h"

typedef struct {
    int argc;
    char **argv;
    GlobalOptionsContext global;
    OptionParseContext parsed;
    OptionsContext file;
    OptionGroup *group;
} FFViveConfiguration;

static const struct {
    enum OptGroup group;
    const char *name;
    int (*open)(const OptionsContext *, const char *, Scheduler *);
} ffc_kinds[] = {
    {GROUP_INFILE, "input", ifile_open}, {GROUP_OUTFILE, "output", of_open},
    {GROUP_DECODER, "decoder", dec_create},
};

static FFViveConfiguration *ffc_job(uint64_t job)
{
    return (FFViveConfiguration *)(uintptr_t)job;
}

bool ffc_split(uint64_t job, uint64_t *status)
{
    FFViveConfiguration *j = ffc_job(job);
    *status = (int64_t)split_commandline(&j->parsed, j->argc, j->argv, options, groups, FF_ARRAY_ELEMS(groups));
    return true;
}

bool ffc_globals(uint64_t job, uint64_t *status)
{
    FFViveConfiguration *j = ffc_job(job);
    *status = (int64_t)parse_optgroup(&j->global, &j->parsed.global_opts, options);
    return true;
}

bool ffc_terminal(void) { term_init(); return true; }

bool ffc_graph_count(uint64_t job, uint64_t *count)
{
    *count = ffc_job(job)->global.nb_filtergraphs;
    return true;
}

bool ffc_graph_create(uint64_t job, uint64_t i, uint64_t *status)
{
    GlobalOptionsContext *g = &ffc_job(job)->global;
    *status = (int64_t)fg_create(NULL, &g->filtergraphs[i], g->sch, NULL);
    g->filtergraphs[i] = NULL;
    return true;
}

bool ffc_group_count(uint64_t job, uint64_t kind, uint64_t *count)
{
    *count = ffc_job(job)->parsed.groups[ffc_kinds[kind].group].nb_groups;
    return true;
}

bool ffc_begin_group(uint64_t job, uint64_t kind, uint64_t i)
{
    FFViveConfiguration *j = ffc_job(job);
    j->group = &j->parsed.groups[ffc_kinds[kind].group].groups[i];
    init_options(&j->file);
    j->file.g = j->group;
    return true;
}

bool ffc_parse_group(uint64_t job, uint64_t *status)
{
    FFViveConfiguration *j = ffc_job(job);
    *status = (int64_t)parse_optgroup(&j->file, j->group, options);
    return true;
}

bool ffc_open_group(uint64_t job, uint64_t kind, uint64_t *status)
{
    FFViveConfiguration *j = ffc_job(job);
    *status = (int64_t)ffc_kinds[kind].open(&j->file, j->group->arg, j->global.sch);
    return true;
}

bool ffc_free_group(uint64_t job) { uninit_options(&ffc_job(job)->file); return true; }

bool ffc_group_message(uint64_t job, uint64_t kind, uint64_t event)
{
    const char *name = ffc_kinds[kind].name, *arg = ffc_job(job)->group->arg;
    switch (event) {
    case 0: av_log(NULL, AV_LOG_ERROR, "Error parsing options for %s file %s.\n", name, arg); break;
    case 1: av_log(NULL, AV_LOG_DEBUG, "Opening an %s file: %s.\n", name, arg); break;
    case 2: av_log(NULL, AV_LOG_ERROR, "Error opening %s file %s.\n", name, arg); break;
    case 3: av_log(NULL, AV_LOG_DEBUG, "Successfully opened the file.\n"); break;
    }
    return true;
}

bool ffc_bind(uint64_t *status) { *status = (int64_t)fg_finalise_bindings(); return true; }
bool ffc_start_times(void) { correct_input_start_times(); return true; }
bool ffc_sync(uint64_t *status) { *status = (int64_t)apply_sync_offsets(); return true; }
bool ffc_free_graph(uint64_t job, uint64_t i)
{
    av_freep(&ffc_job(job)->global.filtergraphs[i]);
    return true;
}

bool ffc_free_context(uint64_t job)
{
    FFViveConfiguration *j = ffc_job(job);
    av_freep(&j->global.filtergraphs);
    uninit_parse_context(&j->parsed);
    return true;
}

bool ffc_error_message(uint64_t phase, uint64_t status)
{
    static const char *const phases[] = {
        "", "splitting the argument list", "parsing global options", "opening input files",
        "opening output files", "creating loopback decoders", "binding filtergraph inputs/outputs",
    };
    av_log(NULL, AV_LOG_FATAL, "Error %s: %s\n", phases[phase], av_err2str((int)status));
    return true;
}
