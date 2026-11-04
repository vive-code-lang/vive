// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#define _POSIX_C_SOURCE 200809L
#include "point_plan.h"
#include "plan_wire.inc"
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

bool point_plan_open(struct point_plan *plan, const uint8_t *bytes, size_t size) {
    uint64_t flags, response, rsize, source, ssize, errors, esize, at;
    if (!vive_point_plan_header(bytes, size, &flags, &response, &rsize, &source, &ssize,
                                &plan->offset, &plan->limit, &errors, &esize, &at)) return false;
    plan->wire = (struct point_name){bytes, size};
    plan->flags = flags;
    plan->doc = bytes + 1;
    plan->response = (struct point_name){bytes + response, rsize};
    plan->source = (struct point_name){bytes + source, ssize};
    plan->window_errors = (struct point_name){bytes + errors, esize};
    size_t capacity = (size - at) / 8; /* minimum encoded field size */
    if (!capacity || !(plan->fields = calloc(capacity, sizeof(*plan->fields)))) return false;
    while (at < size) {
        uint64_t ordinal;
        if (!vive_point_plan_field(bytes, size, at, &ordinal, &response, &rsize, &source, &ssize)) {
            free(plan->fields);
            return false;
        }
        plan->fields[plan->field_count++] = (struct point_field){
            .ordinal=ordinal, .wire_offset=at, .response={bytes + response, rsize}, .source={bytes + source, ssize}};
        at = source + ssize;
    }
    return true;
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
    const struct point_name errors = root->window_errors;
    uint64_t at = 0, next_ordinal = 0;
    while (at < errors.size) {
        uint64_t argument, type, duplicate, ordinal, start, length;
        if (!vive_point_plan_event(errors.data, errors.size, at, next_ordinal, &argument, &type,
                                   &duplicate, &ordinal, &start, &length)) return POINT_PLAN_INTERNAL;
        struct point_name literal = {errors.data + start, length};
        next_ordinal = ordinal;
        at = start + length;
        if (type && root->collection) {
            unsigned kind = type == 3 ? 3 : type - 1;
            enum point_plan_status status = int_argument_error(v, argument, kind, literal);
            if (status != POINT_PLAN_VALID) return status;
        }
        if (duplicate) {
            enum point_plan_status status = int_argument_error(v, argument, 2, (struct point_name){0});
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
    uint64_t positions[n];
    memset(ordered, 0, sizeof(ordered));
    for (size_t i = 0; i < n; ++i) {
        struct point_field *field = &root->fields[i];
        if (field->ordinal >= n || ordered[field->ordinal]) return POINT_PLAN_INTERNAL;
        ordered[field->ordinal] = field;
        positions[i] = field->wire_offset;
    }
    for (size_t i = 0; i < n; ++i) {
        uint64_t start = (size_t)(ordered[i] - root->fields), stop;
        if (!vive_point_alias_group(root->wire.data, root->wire.size, positions, n, start, &stop))
            return POINT_PLAN_INTERNAL;
        uint64_t a = start, b = start + 1;
        while (a + 1 < stop) {
            uint64_t left, right;
            if (!vive_point_conflict_pair(root->wire.data, root->wire.size, positions, n,
                                          a, b, stop, &left, &right)) return POINT_PLAN_INTERNAL;
            if (left == stop) break;
            const struct point_field *field = &root->fields[left];
            enum point_plan_status status = conflict(v, field->response, field->source, root->fields[right].source);
            if (status != POINT_PLAN_VALID) return status;
            a = left;
            b = right + 1;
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
