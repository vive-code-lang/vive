/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_LADSPA_REGISTRY_H
#define VIVE_LADSPA_REGISTRY_H
#include "ladspa_registry_api.h"
#include "libavutil/intfloat.h"

static const LADSPA_Descriptor *vlr_desc(uint64_t descriptor)
{
    return (const LADSPA_Descriptor *)(uintptr_t)descriptor;
}

bool vlr_control_port(uint64_t h, uint64_t output, uint64_t index, uint64_t *port, uint64_t *bits)
{
    const LADSPAContext *s = lp_state(h);
    *port = output ? s->ocmap[index] : s->icmap[index];
    *bits = av_float2int(output ? s->octlv[index] : s->ictlv[index]);
    return true;
}

bool vlr_hint(uint64_t h, uint64_t port, uint64_t *flags, uint64_t *lo, uint64_t *hi)
{
    const LADSPA_PortRangeHint *hint = &lp_state(h)->desc->PortRangeHints[port];
    *flags = hint->HintDescriptor;
    *lo = av_float2int(hint->LowerBound);
    *hi = av_float2int(hint->UpperBound);
    return true;
}

bool vlr_latency_name(uint64_t h, uint64_t port, uint64_t *yes)
{
    *yes = !av_strcasecmp("latency", lp_state(h)->desc->PortNames[port]);
    return true;
}

bool vlr_round_latency(uint64_t bits, uint64_t *samples)
{
    *samples = (int)lrintf(av_int2float(bits));
    return true;
}

bool vlr_port_error(uint64_t h, uint64_t index, uint64_t reason, uint64_t bits)
{
    AVFilterContext *ctx = lp_ctx(h);
    const LADSPAContext *s = ctx->priv;
    if (!reason)
        av_log(ctx, AV_LOG_ERROR, "Control c%ld is out of range [0 - %lu].\n",
               (long)index, s->nb_inputcontrols);
    else
        av_log(ctx, AV_LOG_ERROR, "%s: input control c%ld is %s boundary of %0.4f.\n",
               s->desc->Label, (long)index, reason == 1 ? "below lower" : "above upper", av_int2float(bits));
    return true;
}

bool vlr_write_control(uint64_t h, uint64_t index, uint64_t bits)
{
    lp_state(h)->ictlv[index] = av_int2float(bits);
    return true;
}

bool vlr_log_control(uint64_t h, uint64_t level, uint64_t index, uint64_t port, uint64_t event, uint64_t bits)
{
    AVFilterContext *ctx = lp_ctx(h);
    const float value = av_int2float(bits);
    switch (event) {
    case 0: av_log(ctx, level, "c%i: %s [", (int)index, lp_state(h)->desc->PortNames[port]); break;
    case 1: av_log(ctx, level, "toggled (1 or 0)"); break;
    case 2: av_log(ctx, level, " (default %i)", (int)value); break;
    case 3: av_log(ctx, level, "<int>"); break;
    case 4: av_log(ctx, level, ", min: %i", (int)value); break;
    case 5: av_log(ctx, level, ", max: %i", (int)value); break;
    case 6: av_log(ctx, level, " (value %d)", (int)value); break;
    case 7: av_log(ctx, level, "<float>"); break;
    case 8: av_log(ctx, level, ", min: %f", value); break;
    case 9: av_log(ctx, level, ", max: %f", value); break;
    case 10: av_log(ctx, level, " (value %f)", value); break;
    case 11: av_log(ctx, level, " (default %f)", value); break;
    case 12: av_log(ctx, level, ", multiple of sample rate"); break;
    case 13: av_log(ctx, level, ", logarithmic scale"); break;
    case 14: av_log(ctx, level, "]\n"); break;
    }
    return true;
}

bool vlr_named_value(const uint8_t *arg, size_t len, uint64_t *port, uint64_t *bits)
{
    int index;
    float value;
    if (av_sscanf((const char *)arg, "c%d=%f", &index, &value) != 2)
        return false;
    *port = (unsigned long)index;
    *bits = av_float2int(value);
    return true;
}

bool vlr_parse_value(const uint8_t *arg, size_t len, uint64_t *bits)
{
    float value;
    if (av_sscanf((const char *)arg, "%f", &value) != 1)
        return false;
    *bits = av_float2int(value);
    return true;
}

bool vlr_command_port(const uint8_t *cmd, size_t len, uint64_t *port)
{
    long index;
    if (av_sscanf((const char *)cmd, "c%ld", &index) != 1)
        return false;
    *port = (unsigned long)index;
    return true;
}

bool vlr_mark_set(uint64_t h, uint64_t index)
{
    lp_state(h)->ctl_needs_value[index] = 0;
    return true;
}

bool vlr_invalid_syntax(uint64_t h)
{
    av_log(lp_ctx(h), AV_LOG_ERROR, "Invalid syntax.\n");
    return true;
}

static int find_latency(AVFilterContext *ctx, LADSPAContext *s)
{
    uint64_t samples;
    return vive_ladspa_latency((uintptr_t)ctx, s->nb_outputcontrols, &samples) ? (int)samples : AVERROR_BUG;
}

static bool print_ctl_info(AVFilterContext *ctx, int level, LADSPAContext *s, int ctl,
                           unsigned long *map, LADSPA_Data *values, int print)
{
    return vive_ladspa_print((uintptr_t)ctx, level, ctl, map == s->ocmap, print);
}

static void *vlr_open_directory(const uint8_t *directory, size_t len, const char *name)
{
    char *path = av_asprintf("%.*s/%s.so", (int)len, (const char *)directory, name);
    void *library = NULL;
    if (path) {
        library = dlopen(path, RTLD_LOCAL | RTLD_NOW);
        av_free(path);
    }
    return library;
}

bool vlr_try_directory(uint64_t h, const uint8_t *path, size_t len, uint64_t *loaded)
{
    LADSPAContext *s = lp_state(h);
    s->dl_handle = vlr_open_directory(path, len, s->dl_name);
    *loaded = s->dl_handle != NULL;
    return true;
}

bool vlr_direct_library(uint64_t h, uint64_t *loaded)
{
    LADSPAContext *s = lp_state(h);
    s->dl_handle = dlopen(s->dl_name, RTLD_LOCAL | RTLD_NOW);
    *loaded = s->dl_handle != NULL;
    return true;
}

bool vlr_search_environment(uint64_t h, uint64_t *loaded)
{
    char *paths = av_strdup(getenv("LADSPA_PATH"));
    bool ok = true;
    *loaded = 0;
    if (paths) {
        ok = vive_ladspa_search(h, (const uint8_t *)paths, strlen(paths), loaded);
        av_free(paths);
    }
    return ok;
}

bool vlr_standard_directory(uint64_t h, uint64_t which, uint64_t *loaded)
{
    static const char *const directories[] = { ".ladspa", ".ladspa/lib", "/usr/local/lib/ladspa", "/usr/lib/ladspa" };
    const char *path = directories[which];
    char *owned = NULL;
    bool ok;
    if (which < 2) {
        const char *home = getenv("HOME");
        if (!home || !(owned = av_asprintf("%s/%s", home, path))) {
            *loaded = 0;
            return true;
        }
        path = owned;
    }
    ok = vlr_try_directory(h, (const uint8_t *)path, strlen(path), loaded);
    av_free(owned);
    return ok;
}

bool vlr_descriptor_symbol(uint64_t h, uint64_t *entry)
{
    *entry = (uintptr_t)dlsym(lp_state(h)->dl_handle, "ladspa_descriptor");
    return true;
}

bool vlr_descriptor_at(uint64_t entry, uint64_t index, uint64_t *desc)
{
    *desc = (uintptr_t)((LADSPA_Descriptor_Function)(uintptr_t)entry)(index);
    return true;
}

bool vlr_port_count(uint64_t descriptor, uint64_t *count)
{
    *count = vlr_desc(descriptor)->PortCount;
    return true;
}

bool vlr_port_type(uint64_t descriptor, uint64_t index, uint64_t *flags)
{
    *flags = vlr_desc(descriptor)->PortDescriptors[index];
    return true;
}

bool vlr_match_plugin(uint64_t h, uint64_t descriptor, uint64_t *matches)
{
    const char *label = vlr_desc(descriptor)->Label;
    *matches = label && !strcmp(label, lp_state(h)->plugin);
    return true;
}

bool vlr_list_header(uint64_t h)
{
    AVFilterContext *ctx = lp_ctx(h);
    av_log(ctx, AV_LOG_INFO, "The '%s' library contains the following plugins:\n", lp_state(h)->dl_name);
    av_log(ctx, AV_LOG_INFO, "I = Input Channels\n");
    av_log(ctx, AV_LOG_INFO, "O = Output Channels\n");
    av_log(ctx, AV_LOG_INFO, "I:O %-25s %s\n", "Plugin", "Description");
    av_log(ctx, AV_LOG_INFO, "\n");
    return true;
}

bool vlr_list_entry(uint64_t h, uint64_t descriptor, uint64_t inputs, uint64_t outputs)
{
    AVFilterContext *ctx = lp_ctx(h);
    const LADSPA_Descriptor *d = vlr_desc(descriptor);
    av_log(ctx, AV_LOG_INFO, "%lu:%lu %-25s %s\n", (unsigned long)inputs, (unsigned long)outputs,
           d->Label, (const char *)av_x_if_null(d->Name, "?"));
    av_log(ctx, AV_LOG_VERBOSE, "Maker: %s\n", (const char *)av_x_if_null(d->Maker, "?"));
    av_log(ctx, AV_LOG_VERBOSE, "Copyright: %s\n", (const char *)av_x_if_null(d->Copyright, "?"));
    return true;
}

bool vlr_select_descriptor(uint64_t h, uint64_t descriptor)
{
    lp_state(h)->desc = vlr_desc(descriptor);
    return true;
}

bool vlr_allocate_port_field(uint64_t h, uint64_t kind, uint64_t count, uint64_t *obtained)
{
    LADSPAContext *s = lp_state(h);
#define VLR_ALLOC(field) (*obtained = (s->field = av_calloc(count, sizeof(*s->field))) != NULL)
    switch (kind) {
    case 0: VLR_ALLOC(ipmap); break;
    case 1: VLR_ALLOC(opmap); break;
    case 2: VLR_ALLOC(icmap); break;
    case 3: VLR_ALLOC(ocmap); break;
    case 4: VLR_ALLOC(ictlv); break;
    case 5: VLR_ALLOC(octlv); break;
    case 6: VLR_ALLOC(ctl_needs_value); break;
    }
#undef VLR_ALLOC
    return true;
}

bool vlr_map_port(uint64_t h, uint64_t kind, uint64_t index, uint64_t port)
{
    LADSPAContext *s = lp_state(h);
    unsigned long *const maps[] = { s->ipmap, s->opmap, s->icmap, s->ocmap };
    maps[kind][index] = port;
    return true;
}

bool vlr_init_value(uint64_t h, uint64_t index, uint64_t bits, uint64_t needed)
{
    LADSPAContext *s = lp_state(h);
    s->ictlv[index] = av_int2float(bits);
    s->ctl_needs_value[index] = needed;
    return true;
}

bool vlr_set_counts(uint64_t h, uint64_t ai, uint64_t ao, uint64_t ci, uint64_t co)
{
    LADSPAContext *s = lp_state(h);
    s->nb_inputs = ai;
    s->nb_outputs = ao;
    s->nb_inputcontrols = ci;
    s->nb_outputcontrols = co;
    return true;
}

bool vlr_apply_options(uint64_t h, uint64_t *code)
{
    LADSPAContext *s = lp_state(h);
    return vive_ladspa_options(h, (uint8_t *)s->options, s->options ? strlen(s->options) : 0,
                               s->nb_inputcontrols, AVERROR(EINVAL), AVERROR_EXIT, AV_LOG_INFO, AV_LOG_ERROR, code);
}

bool vlr_required_value(uint64_t h, uint64_t index, uint64_t *needed)
{
    *needed = lp_state(h)->ctl_needs_value[index];
    return true;
}

bool vlr_append_input(uint64_t h, uint64_t *code)
{
    LADSPAContext *s = lp_state(h);
    AVFilterPad pad = { .type = AVMEDIA_TYPE_AUDIO, .filter_frame = filter_frame, .config_props = config_input };
    pad.name = av_asprintf("in0:%s%lu", s->desc->Label, s->nb_inputs);
    *code = pad.name ? ff_append_inpad_free_name(lp_ctx(h), &pad) : AVERROR(ENOMEM);
    return true;
}

bool vlr_report_ports(uint64_t h)
{
    const LADSPAContext *s = lp_state(h);
    AVFilterContext *ctx = lp_ctx(h);
    av_log(ctx, AV_LOG_DEBUG, "ports: %lu\n", s->desc->PortCount);
    av_log(ctx, AV_LOG_DEBUG, "inputs: %lu outputs: %lu\n", s->nb_inputs, s->nb_outputs);
    av_log(ctx, AV_LOG_DEBUG, "input controls: %lu output controls: %lu\n", s->nb_inputcontrols, s->nb_outputcontrols);
    return true;
}

bool vlr_start_clock(uint64_t h)
{
    LADSPAContext *s = lp_state(h);
    s->next_out_pts = s->next_in_pts = AV_NOPTS_VALUE;
    return true;
}

bool vlr_allocate_fifo(uint64_t h)
{
    LADSPAContext *s = lp_state(h);
    s->fifo = av_fifo_alloc2(8, sizeof(MetaItem), AV_FIFO_FLAG_AUTO_GROW);
    return s->fifo != NULL;
}

bool vlr_registry_error(uint64_t h, uint64_t kind, uint64_t index)
{
    AVFilterContext *ctx = lp_ctx(h);
    const LADSPAContext *s = ctx->priv;
    switch (kind) {
    case 0: av_log(ctx, AV_LOG_ERROR, "No plugin name provided\n"); break;
    case 1: av_log(ctx, AV_LOG_ERROR, "Failed to load '%s'\n", s->dl_name); break;
    case 2: av_log(ctx, AV_LOG_ERROR, "Could not find ladspa_descriptor: %s\n", dlerror()); break;
    case 3: av_log(ctx, AV_LOG_ERROR, "Could not find plugin: %s\n", s->plugin); break;
    case 4: av_log(ctx, AV_LOG_ERROR, "Control c%d must be set.\n", (int)index); break;
    }
    return true;
}

bool vlr_help_header(uint64_t h, uint64_t inputs)
{
    const char *format = inputs ? "The '%s' plugin has the following input controls:\n"
                                : "The '%s' plugin does not have any input controls.\n";
    av_log(lp_ctx(h), AV_LOG_INFO, format, lp_state(h)->desc->Label);
    return true;
}

bool vlr_release_info(uint64_t h, uint64_t *count, uint64_t *library, uint64_t *deactivate, uint64_t *cleanup)
{
    const LADSPAContext *s = lp_state(h);
    *count = s->nb_handles;
    *library = s->dl_handle != NULL;
    *deactivate = s->desc && s->desc->deactivate;
    *cleanup = s->desc && s->desc->cleanup;
    return true;
}

bool vlr_deactivate_handle(uint64_t h, uint64_t index)
{
    LADSPAContext *s = lp_state(h);
    s->desc->deactivate(s->handles[index]);
    return true;
}

bool vlr_cleanup_handle(uint64_t h, uint64_t index)
{
    LADSPAContext *s = lp_state(h);
    s->desc->cleanup(s->handles[index]);
    return true;
}

bool vlr_close_library(uint64_t h)
{
    dlclose(lp_state(h)->dl_handle);
    return true;
}

bool vlr_free_field(uint64_t h, uint64_t field)
{
    LADSPAContext *s = lp_state(h);
    switch (field) {
    case 0: av_freep(&s->ipmap); break;
    case 1: av_freep(&s->opmap); break;
    case 2: av_freep(&s->icmap); break;
    case 3: av_freep(&s->ocmap); break;
    case 4: av_freep(&s->ictlv); break;
    case 5: av_freep(&s->octlv); break;
    case 6: av_freep(&s->handles); break;
    case 7: av_freep(&s->ctl_needs_value); break;
    }
    return true;
}

bool vlr_free_fifo(uint64_t h)
{
    av_fifo_freep2(&lp_state(h)->fifo);
    return true;
}

static av_cold int init(AVFilterContext *ctx)
{
    LADSPAContext *s = ctx->priv;
    uint64_t code;
    return vive_ladspa_init((uintptr_t)ctx, s->dl_name != NULL, s->dl_name ? (uint8_t)s->dl_name[0] : 0,
                            s->plugin != NULL, AVERROR(EINVAL), AVERROR(ENOMEM), AVERROR_EXIT, &code)
        ? (int)(int64_t)code : AVERROR_BUG;
}

static av_cold void uninit(AVFilterContext *ctx)
{
    (void)vive_ladspa_uninit((uintptr_t)ctx);
}

static int process_command(AVFilterContext *ctx, const char *cmd, const char *args,
                           char *res, int res_len, int flags)
{
    const LADSPAContext *s = ctx->priv;
    uint64_t code;
    return vive_ladspa_command((uintptr_t)ctx, (const uint8_t *)cmd, strlen(cmd),
                               (const uint8_t *)args, strlen(args), s->nb_inputcontrols, AVERROR(EINVAL), &code)
        ? (int)(int64_t)code : AVERROR_BUG;
}
#endif
