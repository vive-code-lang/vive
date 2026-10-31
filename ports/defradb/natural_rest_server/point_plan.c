// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#define _POSIX_C_SOURCE 200809L
#include "point_plan.h"
#include "registry.h"
#include "../natural_graphql_point/errors.h"
#include "../natural_graphql_point/point.h"

#include <stdlib.h>
#include <string.h>

#define NAME(s) {(const uint8_t *)(s), sizeof(s) - 1}
#define COUNT(a) (sizeof(a) / sizeof((a)[0]))

static const struct point_name query = NAME("Query"), commits = NAME("_commits");
static const struct point_name aggregates[] = {
    NAME("AVG"), NAME("COUNT"), NAME("MAX"), NAME("MIN"), NAME("SUM")
};
static const struct point_name collection_fields[] = {
    NAME("GROUP"), NAME("SIMILARITY"), NAME("_deleted"), NAME("_docID"), NAME("_version")
};
static const struct point_name query_meta[] = {
    NAME("__schema"), NAME("__type"), NAME("__typename")
};

static bool equal(struct point_name a, struct point_name b) {
    return a.size == b.size && !memcmp(a.data, b.data, a.size);
}

static bool contains(const struct point_name *names, size_t count, struct point_name name) {
    for (size_t i = 0; i < count; ++i)
        if (equal(names[i], name)) return true;
    return false;
}

static bool aggregate(struct point_name name) {
    return contains(aggregates, COUNT(aggregates), name);
}

static bool generated_field(struct point_name name) {
    return aggregate(name) || contains(collection_fields, COUNT(collection_fields), name);
}

struct cursor {
    const uint8_t *at;
    size_t left;
};

static const uint8_t *take(struct cursor *cursor, size_t n) {
    if (n > cursor->left) return NULL;
    const uint8_t *start = cursor->at;
    cursor->at += n;
    cursor->left -= n;
    return start;
}

static size_t u16le(const uint8_t *p) { return p[0] | ((size_t)p[1] << 8); }

static uint64_t u64le(const uint8_t *p) {
    uint64_t value = 0;
    for (unsigned i = 0; i < 8; ++i) value |= (uint64_t)p[i] << (8 * i);
    return value;
}

static bool take_name(struct cursor *cursor, struct point_name *name) {
    const uint8_t *length = take(cursor, 2);
    if (!length) return false;
    name->size = u16le(length);
    if (!name->size) return false;
    name->data = take(cursor, name->size);
    return name->data != NULL;
}

bool point_plan_open(struct point_plan *plan, const uint8_t *bytes, size_t size) {
    struct cursor payload = {bytes, size};
    const uint8_t *flags = take(&payload, 1);
    if (!flags || !(plan->doc = take(&payload, 40)) ||
        !take_name(&payload, &plan->response) || !take_name(&payload, &plan->source)) return false;
    plan->flags = *flags;
    if (plan->flags & VIVE_POINT_ROOT_WINDOW) {
        const uint8_t *window = take(&payload, 18);
        if (!window) return false;
        plan->offset = u64le(window + 2);
        plan->limit = u64le(window + 10);
        plan->window_errors.size = u16le(window);
        plan->window_errors.data = take(&payload, plan->window_errors.size);
        if (!plan->window_errors.data) return false;
    }
    // Each selection has an ordinal and two length-prefixed, nonempty names.
    size_t capacity = payload.left / 8;
    if (!capacity || !(plan->fields = calloc(capacity, sizeof(*plan->fields)))) return false;
    while (payload.left) {
        const uint8_t *ordinal = take(&payload, 2);
        if (!ordinal || plan->field_count == capacity) break;
        struct point_field *field = &plan->fields[plan->field_count++];
        field->ordinal = u16le(ordinal);
        if (!take_name(&payload, &field->response) || !take_name(&payload, &field->source)) break;
        if (!payload.left) return true;
    }
    free(plan->fields);
    return false;
}

static struct point_name collection_name(const struct collection *collection) {
    return (struct point_name){collection->schema.name, collection->schema.name_size};
}

// Resolve all supported scalars before writing errors. The original server can
// apply other rules to a generated field (e.g. GROUP needs a sub-selection).
static enum point_plan_status resolve(struct point_plan *root, struct registry *registry,
                                      struct collection *fixed) {
    if (fixed) root->collection = equal(root->source, collection_name(fixed)) ? fixed : NULL;
    else root->collection = registry_find(registry, root->source.data, root->source.size);
    if (!root->collection) {
        if (equal(root->source, commits) || contains(query_meta, COUNT(query_meta), root->source) ||
            ((fixed || registry->first) && aggregate(root->source))) return POINT_PLAN_UNSUPPORTED;
        return POINT_PLAN_VALID;
    }
    const struct schema *s = &root->collection->schema;
    for (size_t j = 0; j < root->field_count; ++j) {
        struct point_field *field = &root->fields[j];
        if (s->bind_size < 3 || !vive_graphql_point_field(s->bind + 3, s->bind_size - 3,
                field->source.data, field->source.size, &field->selection)) return POINT_PLAN_INTERNAL;
        if (field->selection == VIVE_POINT_UNKNOWN && generated_field(field->source))
            return POINT_PLAN_UNSUPPORTED;
    }
    return POINT_PLAN_VALID;
}

static bool write_candidate(FILE *list, struct point_name name) {
    const uint8_t length[2] = {(uint8_t)name.size, (uint8_t)(name.size >> 8)};
    return fwrite(length, 1, sizeof(length), list) == sizeof(length) &&
           fwrite(name.data, 1, name.size, list) == name.size;
}

static bool write_candidates(FILE *list, struct registry *registry, struct collection *fixed,
                             const struct collection *parent) {
    const struct collection *first = fixed ? fixed : registry->first;
    if (!parent && !write_candidate(list, commits)) return false;
    if (!first) return true;
    for (size_t i = 0; i < COUNT(aggregates); ++i)
        if (!write_candidate(list, aggregates[i])) return false;
    if (!parent) {
        for (const struct collection *c = first; c; c = fixed ? NULL : c->next) {
            struct point_name name = collection_name(c);
            if (!aggregate(name) && !equal(name, commits) && !write_candidate(list, name)) return false;
        }
        return true;
    }
    for (size_t i = 0; i < COUNT(collection_fields); ++i)
        if (!write_candidate(list, collection_fields[i])) return false;
    // The checked point resolver has validated count, the version and each
    // tag/name pair. The binding frame starts with its three transport bytes.
    const uint8_t *layout = parent->schema.bind + 3;
    size_t pos = 60;
    for (size_t i = 0; i < layout[0]; ++i) {
        size_t n = layout[pos + 1];
        struct point_name name = {layout + pos + 2, n};
        if (!generated_field(name) && !write_candidate(list, name)) return false;
        pos += 2 + n;
    }
    return true;
}

struct validation {
    struct registry *registry;
    struct collection *fixed;
    FILE *errors;
    size_t count;
    uint8_t work[2 * VIVE_POINT_REQUEST_JSON_MAX], object[2 * VIVE_POINT_REQUEST_JSON_MAX];
};

static enum point_plan_status emit(struct validation *v, const uint8_t *object, size_t size) {
    if ((v->count && fputc(',', v->errors) == EOF) ||
        fwrite(object, 1, size, v->errors) != size) return POINT_PLAN_INTERNAL;
    ++v->count;
    return POINT_PLAN_VALID;
}

static enum point_plan_status unknown(struct validation *v, struct point_name field,
                                      const struct collection *parent) {
    char *names = NULL;
    size_t size = 0;
    FILE *list = open_memstream(&names, &size);
    if (!list) return POINT_PLAN_INTERNAL;
    bool ok = write_candidates(list, v->registry, v->fixed, parent);
    if (fclose(list)) ok = false;
    if (!ok) { free(names); return POINT_PLAN_INTERNAL; }
    struct point_name type = parent ? collection_name(parent) : query;
    uint64_t written;
    ok = vive_point_unknown(field.data, field.size, type.data, type.size,
                            (uint8_t *)names, size, v->work, sizeof(v->work),
                            v->object, sizeof(v->object), &written);
    free(names);
    // A large registry may have more than twelve eligible suggestions.
    return ok ? emit(v, v->object, written) : POINT_PLAN_UNSUPPORTED;
}

static enum point_plan_status conflict(struct validation *v, struct point_name response,
                                       struct point_name left, struct point_name right) {
    uint64_t written;
    if (!vive_point_conflict(response.data, response.size, left.data, left.size,
                             right.data, right.size, v->work, sizeof(v->work),
                             v->object, sizeof(v->object), &written)) return POINT_PLAN_INTERNAL;
    return emit(v, v->object, written);
}

static enum point_plan_status int_argument_error(struct validation *v, unsigned argument,
                                                 unsigned kind, struct point_name literal) {
    // The printed GraphQL literal can grow before JSON repeats it in the message.
    size_t scratch = 12 * literal.size + 128, output = 2 * scratch + 128;
    size_t temporary = kind == 3 ? scratch : 0;
    uint8_t *buffer = malloc(scratch + temporary + output);
    if (!buffer) return POINT_PLAN_INTERNAL;
    uint8_t *object = buffer + scratch + temporary;
    uint64_t written;
    bool ok = true;
    if (kind == 3) {
        ok = vive_point_window_list(literal.data, literal.size, buffer, scratch,
                                    buffer + scratch, temporary, &written);
        if (ok) literal = (struct point_name){buffer + scratch, written};
        kind = 0;
    }
    if (ok) ok = vive_point_int_error(literal.data, literal.size, argument, kind,
                                      buffer, scratch, object, output, &written);
    enum point_plan_status status = ok ? emit(v, object, written) : POINT_PLAN_INTERNAL;
    free(buffer);
    return status;
}

static enum point_plan_status validate_window(struct validation *v, const struct point_plan *root) {
    struct cursor errors = {root->window_errors.data, root->window_errors.size};
    size_t next_ordinal = 0;
    while (errors.left) {
        const uint8_t *event = take(&errors, 6);
        if (!event || event[0] < 1 || event[0] > 2 || u16le(event + 2) < next_ordinal) return POINT_PLAN_INTERNAL;
        next_ordinal = u16le(event + 2) + 1;
        unsigned type = event[1] & 127;
        size_t width = u16le(event + 4);
        const uint8_t *data = take(&errors, width);
        if (!data || type > 3) return POINT_PLAN_INTERNAL;
        struct point_name literal = {data, width};
        if (type && root->collection) {
            unsigned kind = type == 3 ? 3 : type - 1;
            enum point_plan_status status = int_argument_error(v, event[0], kind, literal);
            if (status != POINT_PLAN_VALID) return status;
        }
        if (event[1] & 128) {
            enum point_plan_status status = int_argument_error(v, event[0], 2, (struct point_name){0});
            if (status != POINT_PLAN_VALID) return status;
        }
    }
    return POINT_PLAN_VALID;
}

static enum point_plan_status validate_row(struct validation *v, struct point_plan *root) {
    if (!root->collection) {
        enum point_plan_status status = unknown(v, root->source, NULL);
        if (status != POINT_PLAN_VALID) return status;
    }
    enum point_plan_status window = validate_window(v, root);
    if (window != POINT_PLAN_VALID) return window;
    size_t n = root->field_count;
    struct point_field *ordered[n];
    memset(ordered, 0, sizeof(ordered));
    for (size_t i = 0; i < n; ++i) {
        struct point_field *field = &root->fields[i];
        if (field->ordinal >= n || ordered[field->ordinal]) return POINT_PLAN_INTERNAL;
        ordered[field->ordinal] = field;
    }
    // The validator visits each alias group at its first source occurrence,
    // comparing all source-ordered pairs within it before descending to fields.
    for (size_t i = 0; i < n; ++i) {
        struct point_field *start = ordered[i];
        if (start != root->fields && equal(start[-1].response, start->response)) continue;
        struct point_field *end = start + 1;
        while (end != root->fields + n && equal(start->response, end->response)) ++end;
        for (struct point_field *a = start; a != end; ++a)
            for (struct point_field *b = a + 1; b != end; ++b)
                if (!equal(a->source, b->source)) {
                    enum point_plan_status status = conflict(v, a->response, a->source, b->source);
                    if (status != POINT_PLAN_VALID) return status;
                }
    }
    if (root->collection)
        for (size_t i = 0; i < n; ++i) {
            struct point_field *field = ordered[i];
            if (field->selection == VIVE_POINT_UNKNOWN) {
                enum point_plan_status status = unknown(v, field->source, root->collection);
                if (status != POINT_PLAN_VALID) return status;
            }
        }
    return POINT_PLAN_VALID;
}

enum point_plan_status point_plan_validate(struct point_plan *plan, struct registry *registry,
                                          struct collection *fixed, FILE *errors, size_t *error_count) {
    *error_count = 0;
    enum point_plan_status status = resolve(plan, registry, fixed);
    if (status != POINT_PLAN_VALID) return status;
    struct validation v = {.registry = registry, .fixed = fixed, .errors = errors};
    if (status == POINT_PLAN_VALID) status = validate_row(&v, plan);
    *error_count = v.count;
    return status;
}
