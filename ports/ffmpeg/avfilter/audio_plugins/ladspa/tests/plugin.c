/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <ladspa.h>
#include <stdlib.h>

enum Mode { ECHO, SEPARATE, REQUIRED, REFUSE_SECOND, SPLIT, SWAP, METER, TONE, DELAY_SPLIT };
typedef struct {
    enum Mode mode;
    LADSPA_Data *port[16];
    LADSPA_Data history[4096];
    unsigned next;
    int active;
} Instance;

static unsigned live, created, activated, deactivated, destroyed, alias_errors;

/* The direct API exercise holds this library open across the failed graph and
 * its replacement so a fresh dlopen cannot mask a leaked plugin instance. */
void fixture_counts(unsigned out[6]);
void fixture_counts(unsigned out[6])
{
    out[0] = live; out[1] = created; out[2] = activated;
    out[3] = deactivated; out[4] = destroyed; out[5] = alias_errors;
}

static LADSPA_Handle attach(const LADSPA_Descriptor *desc, unsigned long rate)
{
    enum Mode mode = (enum Mode)(desc->UniqueID - 64001);
    if (mode == REFUSE_SECOND && live)
        return NULL;
    Instance *s = calloc(1, sizeof(*s));
    if (s) {
        s->mode = mode;
        s->active = mode == METER;
        live++;
        created++;
    }
    return s;
}

static void bind_port(LADSPA_Handle handle, unsigned long port, LADSPA_Data *address)
{
    ((Instance *)handle)->port[port] = address;
}

static void start(LADSPA_Handle handle) { ((Instance *)handle)->active = 1; activated++; }
static void stop(LADSPA_Handle handle)
{
    if (handle) {
        ((Instance *)handle)->active = 0;
        deactivated++;
    }
}
static void destroy(LADSPA_Handle handle)
{
    if (handle) { live--; destroyed++; free(handle); }
}

static void run_frames(LADSPA_Handle handle, unsigned long count)
{
    Instance *s = handle;
    LADSPA_Data **p = s->port;
    if (!s->active) abort();
    switch (s->mode) {
    case SPLIT:
        for (unsigned long i = 0; i < count; i++) {
            float x = p[1][i]; p[0][i] = x * 0.5f; p[2][i] = -x;
        }
        break;
    case DELAY_SPLIT:
        for (unsigned long i = 0; i < count; i++, s->next++) {
            float y = s->history[(s->next - 5u) & 4095u];
            s->history[s->next & 4095u] = p[1][i];
            p[0][i] = y;
            p[2][i] = -y;
        }
        *p[3] = 5;
        break;
    case SWAP:
        for (unsigned long i = 0; i < count; i++) {
            float left = p[1][i], right = p[3][i]; p[0][i] = right; p[2][i] = left;
        }
        break;
    case METER:
        *p[1] = count ? p[0][count - 1] : 0;
        break;
    case TONE:
        for (unsigned long i = 0; i < count; i++, s->next++) {
            p[0][i] = *p[2 + s->next % 12];
            p[1][i] = (float)s->next;
        }
        break;
    default: {
        unsigned delay = (unsigned)*p[3];
        if (s->mode == SEPARATE && p[0] == p[2]) alias_errors++;
        for (unsigned long i = 0; i < count; i++, s->next++) {
            float x = p[0][i], y = delay ? s->history[(s->next - delay) & 4095u] : x;
            s->history[s->next & 4095u] = x;
            p[2][i] = alias_errors ? -8192.f : y * *p[1];
        }
        *p[4] = 37.f;
        *p[5] = (float)delay;
        break;
    }
    }
}

#define AIN (LADSPA_PORT_AUDIO | LADSPA_PORT_INPUT)
#define AOUT (LADSPA_PORT_AUDIO | LADSPA_PORT_OUTPUT)
#define CIN (LADSPA_PORT_CONTROL | LADSPA_PORT_INPUT)
#define COUT (LADSPA_PORT_CONTROL | LADSPA_PORT_OUTPUT)
#define RANGE (LADSPA_HINT_BOUNDED_BELOW | LADSPA_HINT_BOUNDED_ABOVE)
#define GAIN_HINT (RANGE | LADSPA_HINT_DEFAULT_1)
#define DELAY_HINT (RANGE | LADSPA_HINT_INTEGER | LADSPA_HINT_DEFAULT_MINIMUM)
static const LADSPA_PortDescriptor effect_ports[] = { AIN, CIN, AOUT, CIN, COUT, COUT };
static const char *const effect_names[] = { "Input", "Gain", "Output", "Delay", "Meter", "LaTeNcY" };
static const LADSPA_PortRangeHint effect_hints[] = { {0}, {GAIN_HINT, 0.5f, 2}, {0}, {DELAY_HINT, 0, 4095}, {0}, {0} };
static const LADSPA_PortRangeHint required_hints[] = { {0}, {RANGE, 0.5f, 2}, {0}, {DELAY_HINT, 0, 4095}, {0}, {0} };
static const LADSPA_PortDescriptor split_ports[] = { AOUT, AIN, AOUT };
static const char *const split_names[] = { "Left", "Input", "Right" };
static const LADSPA_PortDescriptor delay_split_ports[] = { AOUT, AIN, AOUT, COUT };
static const char *const delay_split_names[] = { "Left", "Input", "Right", "Latency" };
static const LADSPA_PortDescriptor swap_ports[] = { AOUT, AIN, AOUT, AIN };
static const char *const swap_names[] = { "Left out", "Left in", "Right out", "Right in" };
static const LADSPA_PortDescriptor meter_ports[] = { AIN, COUT };
static const char *const meter_names[] = { "Input", "Meter" };
static const LADSPA_PortRangeHint no_hints[4] = { {0} };

static const LADSPA_PortDescriptor tone_ports[] = {
    AOUT, AOUT, CIN, CIN, CIN, CIN, CIN, CIN, CIN, CIN, CIN, CIN, CIN, CIN
};
static const char *const tone_names[] = {
    "Value", "Sample", "Minimum", "Maximum", "Low", "Middle", "High",
    "Log low", "Log middle", "Log high", "Off", "One", "Hundred", "Concert A"
};
static const LADSPA_PortRangeHint tone_hints[] = {
    {0}, {0},
    {RANGE | LADSPA_HINT_DEFAULT_MINIMUM, -2, 6}, {RANGE | LADSPA_HINT_DEFAULT_MAXIMUM, -2, 6},
    {RANGE | LADSPA_HINT_DEFAULT_LOW, -2, 6}, {RANGE | LADSPA_HINT_DEFAULT_MIDDLE, -2, 6},
    {RANGE | LADSPA_HINT_DEFAULT_HIGH, -2, 6},
    {RANGE | LADSPA_HINT_LOGARITHMIC | LADSPA_HINT_DEFAULT_LOW, 1, 16},
    {RANGE | LADSPA_HINT_LOGARITHMIC | LADSPA_HINT_DEFAULT_MIDDLE, 1, 16},
    {RANGE | LADSPA_HINT_LOGARITHMIC | LADSPA_HINT_DEFAULT_HIGH, 1, 16},
    {LADSPA_HINT_TOGGLED | LADSPA_HINT_DEFAULT_0, 0, 1},
    {LADSPA_HINT_DEFAULT_1 | LADSPA_HINT_SAMPLE_RATE, 0, 1},
    {LADSPA_HINT_INTEGER | LADSPA_HINT_DEFAULT_100, 0, 100},
    {LADSPA_HINT_DEFAULT_440, 0, 0},
};

#define ITEM(mode, label, props, family, hint) { \
    .UniqueID = 64001 + mode, .Label = label, .Properties = props, .Name = label, \
    .Maker = "Vive", .Copyright = "Apache-2.0 WITH LLVM-exception", \
    .PortCount = sizeof(family##_ports) / sizeof(*family##_ports), .PortDescriptors = family##_ports, \
    .PortNames = family##_names, .PortRangeHints = hint, .instantiate = attach, .connect_port = bind_port, \
    .activate = mode == METER ? NULL : start, .run = run_frames, \
    .deactivate = mode == METER ? NULL : stop, .cleanup = destroy }
static const LADSPA_Descriptor descriptors[] = {
    ITEM(ECHO, "echo", 0, effect, effect_hints),
    ITEM(SEPARATE, "separate", LADSPA_PROPERTY_INPLACE_BROKEN, effect, effect_hints),
    ITEM(REQUIRED, "required", 0, effect, required_hints),
    ITEM(REFUSE_SECOND, "refuse_second", 0, effect, effect_hints),
    ITEM(SPLIT, "split", LADSPA_PROPERTY_INPLACE_BROKEN, split, no_hints),
    ITEM(SWAP, "swap", 0, swap, no_hints),
    ITEM(METER, "meter", 0, meter, no_hints),
    ITEM(TONE, "tone", 0, tone, tone_hints),
    ITEM(DELAY_SPLIT, "delay_split", LADSPA_PROPERTY_INPLACE_BROKEN, delay_split, no_hints),
};
const LADSPA_Descriptor *ladspa_descriptor(unsigned long index)
{
    return index < sizeof(descriptors) / sizeof(*descriptors) ? &descriptors[index] : NULL;
}
