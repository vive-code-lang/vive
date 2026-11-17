/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg LV2 host, copyright (c) Paul B Mahol and David Robillard. */
#ifndef VIVE_LV2_ADAPTER_H
#define VIVE_LV2_ADAPTER_H
#include "lv2_host.h"
#include "plugin_host_adapter.h"
#include "libavutil/intfloat.h"

VIVE_PLUGIN_FORMAT_HOST(lv2)
static int filter_frame(AVFilterLink *inlink, AVFrame *in);

static inline AVFilterContext *vlu_ctx(uint64_t h)
{
    return (AVFilterContext *)(uintptr_t)h;
}
static inline LV2Context *vlu_state(uint64_t h) { return vlu_ctx(h)->priv; }
static inline AVFrame *vlu_frame(uint64_t h) { return (AVFrame *)(uintptr_t)h; }
static inline URITable *vlu_table(uint64_t h) { return (URITable *)(uintptr_t)h; }
static inline const LilvPort *vlu_lilv_port(uint64_t h) { return (const LilvPort *)(uintptr_t)h; }

bool vlu_uri_equal(uint64_t h, uint64_t index, uint64_t uri, uint64_t *equal)
{
    *equal = !strcmp(vlu_table(h)->uris[index], (const char *)(uintptr_t)uri);
    return true;
}
bool vlu_uri_grow(uint64_t h, uint64_t count)
{
    URITable *t = vlu_table(h);
    char **grown = av_calloc(count + 1, sizeof(*grown));
    if (!grown) return false;
    if (count) memcpy(grown, t->uris, count * sizeof(*grown));
    av_free(t->uris);
    t->uris = grown;
    return true;
}
bool vlu_uri_save(uint64_t h, uint64_t index, uint64_t uri, uint64_t next)
{
    URITable *t = vlu_table(h);
    t->uris[index] = av_strdup((const char *)(uintptr_t)uri);
    if (!t->uris[index]) return false;
    t->n_uris = next;
    return true;
}
bool vlu_uri_free(uint64_t h, uint64_t index) { av_freep(&vlu_table(h)->uris[index]); return true; }
bool vlu_uri_drop(uint64_t h) { av_freep(&vlu_table(h)->uris); return true; }
static LV2_URID uri_table_map(LV2_URID_Map_Handle handle, const char *uri)
{
    URITable *t = handle;
    uint64_t id;
    return vive_lv2_uri_map((uintptr_t)t, (uintptr_t)uri, t->n_uris, &id) ? id : 0;
}
static const char *uri_table_unmap(LV2_URID_Map_Handle handle, LV2_URID id)
{
    URITable *t = handle;
    uint64_t index;
    return vive_lv2_uri_index(t->n_uris, id, &index) && index < t->n_uris ? t->uris[index] : NULL;
}

static const struct { size_t member; const char *uri; } vlu_nodes[] = {
    { offsetof(LV2Context, lv2_InputPort), LV2_CORE__InputPort },
    { offsetof(LV2Context, lv2_OutputPort), LV2_CORE__OutputPort },
    { offsetof(LV2Context, lv2_AudioPort), LV2_CORE__AudioPort },
    { offsetof(LV2Context, lv2_ControlPort), LV2_CORE__ControlPort },
    { offsetof(LV2Context, lv2_Optional), LV2_CORE__connectionOptional },
    { offsetof(LV2Context, atom_AtomPort), LV2_ATOM__AtomPort },
    { offsetof(LV2Context, atom_Sequence), LV2_ATOM__Sequence },
    { offsetof(LV2Context, urid_map), LV2_URID__map },
    { offsetof(LV2Context, powerOf2BlockLength), LV2_BUF_SIZE__powerOf2BlockLength },
    { offsetof(LV2Context, fixedBlockLength), LV2_BUF_SIZE__fixedBlockLength },
    { offsetof(LV2Context, boundedBlockLength), LV2_BUF_SIZE__boundedBlockLength },
    { offsetof(LV2Context, lv2_CVPort), LV2_CORE__CVPort },
};
static LilvNode **vlu_node(LV2Context *s, uint64_t index)
{
    return (LilvNode **)((uint8_t *)s + vlu_nodes[index].member);
}
bool vlu_new_world(uint64_t h)
{
    LV2Context *s = vlu_state(h);
    s->world = lilv_world_new();
    return s->world != NULL;
}
bool vlu_plugin_uri(uint64_t h, uint64_t *uri)
{
    LV2Context *s = vlu_state(h);
    *uri = (uintptr_t)lilv_new_uri(s->world, s->plugin_uri);
    return true;
}
bool vlu_discover(uint64_t h, uint64_t uri, uint64_t *ports, uint64_t *present)
{
    LV2Context *s = vlu_state(h);
    LilvNode *node = (LilvNode *)(uintptr_t)uri;
    lilv_world_load_all(s->world);
    s->plugin = lilv_plugins_get_by_uri(lilv_world_get_all_plugins(s->world), node);
    lilv_node_free(node);
    s->nb_ports = s->plugin ? lilv_plugin_get_num_ports(s->plugin) : 0;
    *ports = s->nb_ports;
    *present = s->plugin != NULL;
    return true;
}
bool vlu_error(uint64_t h, uint64_t reason)
{
    LV2Context *s = vlu_state(h);
    if (reason == 0) av_log(vlu_ctx(h), AV_LOG_ERROR, "Invalid plugin URI <%s>\n", s->plugin_uri);
    else if (reason == 1) av_log(vlu_ctx(h), AV_LOG_ERROR, "Plugin <%s> not found\n", s->plugin_uri);
    else av_log(vlu_ctx(h), AV_LOG_ERROR, "Failed to instantiate <%s>\n", lilv_node_as_uri(lilv_plugin_get_uri(s->plugin)));
    return true;
}
bool vlu_make_node(uint64_t h, uint64_t index)
{
    LV2Context *s = vlu_state(h);
    *vlu_node(s, index) = lilv_new_uri(s->world, vlu_nodes[index].uri);
    return true;
}
bool vlu_free_node(uint64_t h, uint64_t index) { lilv_node_free(*vlu_node(vlu_state(h), index)); return true; }
bool vlu_port(uint64_t h, uint64_t index, uint64_t *port)
{
    *port = (uintptr_t)lilv_plugin_get_port_by_index(vlu_state(h)->plugin, index);
    return true;
}
bool vlu_class(uint64_t h, uint64_t port, uint64_t kind, uint64_t *yes)
{
    LV2Context *s = vlu_state(h);
    *yes = lilv_port_is_a(s->plugin, vlu_lilv_port(port), *vlu_node(s, kind));
    return true;
}
bool vlu_optional(uint64_t h, uint64_t port, uint64_t *yes)
{
    LV2Context *s = vlu_state(h);
    *yes = lilv_port_has_property(s->plugin, vlu_lilv_port(port), s->lv2_Optional);
    return true;
}
bool vlu_counts(uint64_t h, uint64_t ins, uint64_t outs, uint64_t controls)
{
    LV2Context *s = vlu_state(h);
    s->nb_inputs = ins; s->nb_outputs = outs; s->nb_inputcontrols = controls;
    return true;
}
bool vlu_input_pad(uint64_t h, uint64_t inputs, uint64_t *status)
{
    AVFilterContext *ctx = vlu_ctx(h);
    const LV2Context *s = ctx->priv;
    AVFilterPad pad = {.type = AVMEDIA_TYPE_AUDIO, .filter_frame = filter_frame};
    pad.name = av_asprintf("in0:%s:%u", s->plugin_uri, (unsigned)inputs);
    *status = pad.name ? ff_append_inpad_free_name(ctx, &pad) : AVERROR(ENOMEM);
    return true;
}

static const LV2_Feature vlu_block_features[] = {
    { LV2_BUF_SIZE__powerOf2BlockLength, NULL }, { LV2_BUF_SIZE__fixedBlockLength, NULL },
    { LV2_BUF_SIZE__boundedBlockLength, NULL },
};
bool vlu_features(uint64_t h)
{
    LV2Context *s = vlu_state(h);
    s->uri_table = (URITable){0};
    s->map = (LV2_URID_Map){ &s->uri_table, uri_table_map };
    s->unmap = (LV2_URID_Unmap){ &s->uri_table, uri_table_unmap };
    s->map_feature = (LV2_Feature){ LV2_URID_MAP_URI, &s->map };
    s->unmap_feature = (LV2_Feature){ LV2_URID_UNMAP_URI, &s->unmap };
    s->features[0] = NULL;
    return true;
}
bool vlu_offer_feature(uint64_t h, uint64_t id)
{
    LV2Context *s = vlu_state(h);
    const LV2_Feature *features[] = { &s->map_feature, &s->unmap_feature,
        &vlu_block_features[0], &vlu_block_features[1], &vlu_block_features[2] };
    s->features[id] = features[id];
    s->features[id + 1] = NULL;
    return true;
}
bool vlu_effect_link(uint64_t h, uint64_t *rate)
{
    AVFilterContext *ctx = vlu_ctx(h);
    ctx->outputs[0]->format = ctx->inputs[0]->format;
    *rate = ctx->outputs[0]->sample_rate = ctx->inputs[0]->sample_rate;
    return true;
}
bool vlu_copy_layout(uint64_t h, uint64_t *rc)
{
    AVFilterContext *ctx = vlu_ctx(h);
    *rc = av_channel_layout_copy(&ctx->outputs[0]->ch_layout, &ctx->inputs[0]->ch_layout);
    return true;
}
bool vlu_source_link(uint64_t h, uint64_t *rate)
{
    LV2Context *s = vlu_state(h);
    AVFilterLink *out = vlu_ctx(h)->outputs[0];
    *rate = out->sample_rate = s->sample_rate;
    out->time_base = (AVRational){ 1, s->sample_rate };
    return true;
}
bool vlu_instantiate(uint64_t h, uint64_t rate)
{
    LV2Context *s = vlu_state(h);
    s->instance = lilv_plugin_instantiate(s->plugin, rate, s->features);
    return s->instance != NULL;
}
static float **vlu_bank(LV2Context *s, unsigned bank)
{
    float **banks[] = { &s->mins, &s->maxes, &s->controls };
    return banks[bank];
}
bool vlu_allocate(uint64_t h, uint64_t bank, uint64_t count, uint64_t *present)
{
    float **p = vlu_bank(vlu_state(h), bank);
    *p = av_calloc(count, sizeof(float));
    *present = *p != NULL;
    return true;
}
bool vlu_free_storage(uint64_t h, uint64_t bank)
{
    LV2Context *s = vlu_state(h);
    if (bank == 3) av_freep(&s->seq_out);
    else av_freep(vlu_bank(s, bank));
    return true;
}
bool vlu_allocate_atoms(uint64_t h, uint64_t capacity)
{
    LV2Context *s = vlu_state(h);
    s->seq_out = av_malloc(sizeof(*s->seq_out) + capacity);
    return s->seq_out != NULL;
}
bool vlu_ranges(uint64_t h)
{
    LV2Context *s = vlu_state(h);
    lilv_plugin_get_port_ranges_float(s->plugin, s->mins, s->maxes, s->controls);
    return true;
}
bool vlu_has_feature(uint64_t h, uint64_t node, uint64_t *yes)
{
    LV2Context *s = vlu_state(h);
    *yes = lilv_plugin_has_feature(s->plugin, *vlu_node(s, node));
    return true;
}
bool vlu_block_size(uint64_t h, uint64_t size)
{
    FilterLink *in = ff_filter_link(vlu_ctx(h)->inputs[0]);
    in->min_samples = in->max_samples = size;
    return true;
}
bool vlu_activate(uint64_t h)
{
    LV2Context *s = vlu_state(h);
    lilv_instance_activate(s->instance);
    s->instance_activated = 1;
    return true;
}
bool vlu_deactivate(uint64_t h) { lilv_instance_deactivate(vlu_state(h)->instance); return true; }
bool vlu_free_instance(uint64_t h) { lilv_instance_free(vlu_state(h)->instance); return true; }
bool vlu_free_world(uint64_t h) { lilv_world_free(vlu_state(h)->world); return true; }

bool vlu_lookup(uint64_t h, const uint8_t *symbol, size_t length, uint64_t *index)
{
    LV2Context *s = vlu_state(h);
    LilvNode *sym = lilv_new_string(s->world, (const char *)symbol);
    const LilvPort *port = lilv_plugin_get_port_by_symbol(s->plugin, sym);
    lilv_node_free(sym);
    *index = port ? (uint64_t)lilv_port_get_index(s->plugin, port) : UINT64_MAX;
    return true;
}
bool vlu_number(const uint8_t *value, size_t length, uint64_t *bits)
{
    *bits = av_float2int((float)atof((const char *)value));
    return true;
}
bool vlu_store_control(uint64_t h, uint64_t index, uint64_t bits)
{
    vlu_state(h)->controls[index] = av_int2float(bits);
    return true;
}
bool vlu_unknown(uint64_t h, const uint8_t *symbol, size_t length)
{
    av_log(vlu_ctx(h), AV_LOG_WARNING, "Unknown option: <%s>\n", (const char *)symbol);
    return true;
}
bool vlu_syntax_error(uint64_t h) { av_log(vlu_ctx(h), AV_LOG_ERROR, "Invalid syntax.\n"); return true; }
bool vlu_help_header(uint64_t h, uint64_t count)
{
    const char *uri = vlu_state(h)->plugin_uri;
    if (count) av_log(vlu_ctx(h), AV_LOG_INFO, "The '%s' plugin has the following input controls:\n", uri);
    else av_log(vlu_ctx(h), AV_LOG_INFO, "The '%s' plugin does not have any input controls.\n", uri);
    return true;
}
bool vlu_help_port(uint64_t h, uint64_t i, uint64_t p)
{
    LV2Context *s = vlu_state(h);
    const LilvPort *port = vlu_lilv_port(p);
    const LilvNode *sym = lilv_port_get_symbol(s->plugin, port);
    LilvNode *name = lilv_port_get_name(s->plugin, port);
    av_log(vlu_ctx(h), AV_LOG_INFO, "%s\t\t<float> (from %f to %f) (default %f)\t\t%s\n",
           lilv_node_as_string(sym), s->mins[i], s->maxes[i], s->controls[i], lilv_node_as_string(name));
    lilv_node_free(name);
    return true;
}

bool vlu_connect_plane(uint64_t h, uint64_t i, uint64_t frame, uint64_t lane)
{
    lilv_instance_connect_port(vlu_state(h)->instance, i, vlu_frame(frame)->extended_data[lane]);
    return true;
}
bool vlu_connect_atom(uint64_t h, uint64_t i, uint64_t input)
{
    LV2Context *s = vlu_state(h);
    lilv_instance_connect_port(s->instance, i, input ? (void *)s->seq_in : (void *)s->seq_out);
    return true;
}
bool vlu_connect_control(uint64_t h, uint64_t i)
{
    LV2Context *s = vlu_state(h);
    lilv_instance_connect_port(s->instance, i, &s->controls[i]);
    return true;
}
bool vlu_no_direction(uint64_t h, uint64_t i)
{
    av_log(vlu_ctx(h), AV_LOG_WARNING, "port %d neither input nor output, skipping\n", (int)i);
    return true;
}
bool vlu_sequences(uint64_t h, uint64_t capacity)
{
    LV2Context *s = vlu_state(h);
    s->seq_in[0].atom.size = sizeof(LV2_Atom_Sequence_Body);
    s->seq_in[0].atom.type = uri_table_map(&s->uri_table, LV2_ATOM__Sequence);
    s->seq_out->atom.size = capacity;
    s->seq_out->atom.type = uri_table_map(&s->uri_table, LV2_ATOM__Chunk);
    return true;
}
bool vlu_get_audio(uint64_t h, uint64_t count, uint64_t *raw)
{
    AVFrame *frame = ff_get_audio_buffer(vlu_ctx(h)->outputs[0], count);
    *raw = (uintptr_t)frame;
    return frame != NULL;
}
bool vlu_copy_props(uint64_t src, uint64_t dst) { return av_frame_copy_props(vlu_frame(dst), vlu_frame(src)) >= 0; }
bool vlu_free_audio(uint64_t raw) { AVFrame *frame = vlu_frame(raw); av_frame_free(&frame); return true; }
bool vlu_run(uint64_t h, uint64_t count) { lilv_instance_run(vlu_state(h)->instance, count); return true; }
bool vlu_send(uint64_t h, uint64_t frame, uint64_t *status)
{
    *status = ff_filter_frame(vlu_ctx(h)->outputs[0], vlu_frame(frame));
    return true;
}
bool vlu_request_input(uint64_t h, uint64_t *status)
{
    *status = ff_request_frame(vlu_ctx(h)->inputs[0]);
    return true;
}
bool vlu_stamp(uint64_t h, uint64_t raw, uint64_t rate, uint64_t pts, uint64_t next)
{
    AVFrame *frame = vlu_frame(raw);
    frame->sample_rate = rate;
    frame->pts = pts;
    vlu_state(h)->pts = next;
    return true;
}

static av_cold int init(AVFilterContext *ctx)
{
    uint64_t status;
    return vive_lv2_init((uintptr_t)ctx, AVERROR(EINVAL), AVERROR(ENOMEM), &status)
            ? (int)(int64_t)status : AVERROR_BUG;
}
static int config_output(AVFilterLink *link)
{
    AVFilterContext *ctx = link->src;
    LV2Context *s = ctx->priv;
    uint64_t status;
    return vive_lv2_config((uintptr_t)ctx, (uint8_t *)s->options, s->options ? strlen(s->options) + 1 : 0,
               ctx->nb_inputs, s->nb_ports, s->nb_inputs, s->nb_outputs, s->nb_inputcontrols,
               AVERROR(EINVAL), AVERROR(ENOMEM), AVERROR_EXIT, &status) ? (int)(int64_t)status : AVERROR_BUG;
}
static int process_command(AVFilterContext *ctx, const char *cmd, const char *args,
                           char *res, int res_len, int flags)
{
    uint64_t status;
    return vive_lv2_command((uintptr_t)ctx, (const uint8_t *)cmd, strlen(cmd) + 1,
               (const uint8_t *)args, args ? strlen(args) + 1 : 0, &status) ? (int)(int64_t)status : AVERROR_BUG;
}
static int filter_frame(AVFilterLink *in, AVFrame *frame)
{
    AVFilterContext *ctx = in->dst;
    LV2Context *s = ctx->priv;
    uint64_t status;
    return vive_lv2_frame((uintptr_t)ctx, (uintptr_t)frame, s->nb_ports, s->nb_inputs, s->nb_outputs,
               av_frame_is_writable(frame), frame->nb_samples, AVERROR(ENOMEM), &status)
               ? (int)(int64_t)status : AVERROR_BUG;
}
static int request_frame(AVFilterLink *out)
{
    AVFilterContext *ctx = out->src;
    LV2Context *s = ctx->priv;
    uint64_t status;
    return vive_lv2_request((uintptr_t)ctx, ctx->nb_inputs, s->nb_ports, s->pts, s->nb_samples,
               s->duration, s->sample_rate, AVERROR_EOF, AVERROR(ENOMEM), &status)
               ? (int)(int64_t)status : AVERROR_BUG;
}
static int query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **in, AVFilterFormatsConfig **out)
{
    const LV2Context *s = ctx->priv;
    VivePluginFormats q = { .ctx = ctx, .in = in, .out = out, .rate = s->sample_rate };
    uint64_t status;
    return vive_lv2_plugin_formats((uintptr_t)&q, s->nb_inputs, s->nb_outputs, 0, &status)
            ? (int)(int64_t)status : AVERROR_BUG;
}
static av_cold void uninit(AVFilterContext *ctx)
{
    LV2Context *s = ctx->priv;
    vive_lv2_close((uintptr_t)ctx, s->instance_activated, (uintptr_t)&s->uri_table, s->uri_table.n_uris);
}
#endif
