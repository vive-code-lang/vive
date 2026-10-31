// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#define _POSIX_C_SOURCE 200809L
#include "../natural_collection_metadata/metadata.h"
#include "../natural_http/http.h"
#include "../natural_json/document.h"
#include "../natural_json/syntax_error.h"
#include "../natural_json_output/document.h"
#include "../natural_rest/reply.h"
#include "../natural_schema/schema.h"
#include "registry.h"

#include <errno.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

bool vive_rest_schema(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                      uint8_t *, size_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);

struct backend {
    pid_t pid;
    FILE *input, *output;
};

struct application {
    struct registry registry;
    struct collection fixed;
    struct backend child;
    const struct collection *active;
    const char *client;
};

enum { RESPONSE_HEADER_ROOM = 127 };
struct reply {
    uint8_t data[NATURAL_COLLECTION_METADATA_BYTES];
    uint8_t *large;
    uint64_t status, size;
};

struct frame {
    uint8_t data[255];
    size_t size;
};

static volatile sig_atomic_t listener = -1;
static volatile sig_atomic_t stopping;

static void stop(int signal_number) {
    (void)signal_number;
    stopping = 1;
    if (listener >= 0) {
        close(listener);
        listener = -1;
    }
}

static bool check_schema(struct schema *schema) {
    uint8_t records[1024], work[465];
    uint64_t bound, start, width;
    if (!vive_rest_schema(schema->sdl, schema->sdl_size, schema->bind, sizeof(schema->bind),
            records, sizeof(records), work, sizeof(work), &bound, &start, &width, &schema->version_prefix)) return false;
    memcpy(schema->name, schema->sdl + start, width);
    schema->name[width] = 0;
    schema->name_size = width;
    schema->bind_size = bound;
    return true;
}

bool rest_read_schema(const char *path, struct schema *schema) {
    FILE *file = fopen(path, "rb");
    if (!file) return false;
    schema->sdl_size = fread(schema->sdl, 1, sizeof(schema->sdl), file);
    bool ok = !ferror(file) && schema->sdl_size < sizeof(schema->sdl);
    return fclose(file) == 0 && ok && check_schema(schema);
}

static bool close_backend(struct backend *child) {
    if (child->pid <= 0) return true;
    if (child->input) fclose(child->input);
    if (child->output) fclose(child->output);
    int status;
    pid_t pid;
    do { pid = waitpid(child->pid, &status, 0); } while (pid < 0 && errno == EINTR);
    bool ok = pid == child->pid && WIFEXITED(status) && WEXITSTATUS(status) == 0;
    *child = (struct backend){0};
    return ok;
}

static bool start_backend(struct backend *child, const char *exe, const char *path) {
    int input[2], output[2];
    if (pipe(input) < 0) return false;
    if (pipe(output) < 0) { close(input[0]); close(input[1]); return false; }
    child->pid = fork();
    if (child->pid == 0) {
        close(input[1]); close(output[0]);
        if (dup2(input[0], STDIN_FILENO) < 0 || dup2(output[1], STDOUT_FILENO) < 0) _exit(126);
        close(input[0]); close(output[1]);
        execl(exe, exe, "--canonical", path, (char *)NULL);
        perror(exe);
        _exit(127);
    }
    close(input[0]); close(output[1]);
    if (child->pid < 0) { close(input[1]); close(output[0]); return false; }
    child->input = fdopen(input[1], "wb");
    child->output = fdopen(output[0], "rb");
    if (child->input && child->output) return true;
    if (!child->input) close(input[1]);
    if (!child->output) close(output[0]);
    close_backend(child);
    return false;
}

static bool exchange(struct backend *child, const uint8_t *request, size_t length,
                     struct frame *response) {
    if (fwrite(request, 1, length, child->input) != length || fflush(child->input)) return false;
    int width = fgetc(child->output);
    if (width < 2 || fread(response->data, 1, (size_t)width, child->output) != (size_t)width)
        return false;
    response->size = (size_t)width;
    return true;
}

static bool bind_backend(struct backend *child, const struct schema *schema, bool create) {
    const uint8_t query[] = {2, 1, 30};
    struct frame ack;
    if (!exchange(child, query, sizeof(query), &ack)) return false;
    if (ack.data[0] != 0) return false;
    if (ack.data[1] == 0)
        return ack.size == schema->bind_size + 1 &&
               memcmp(ack.data + 2, schema->bind + 1, schema->bind_size - 1) == 0;
    if (!create || ack.size != 2 || ack.data[1] != 7) return false;
    return exchange(child, schema->bind, schema->bind_size, &ack) &&
           ack.size == 10 && ack.data[0] == 0 && ack.data[1] == 0;
}

static bool open_bound(struct backend *child, const char *client, const char *path,
                       const struct schema *schema, bool create) {
    if (!start_backend(child, client, path)) return false;
    if (bind_backend(child, schema, create)) return true;
    close_backend(child);
    return false;
}

static bool check_store(const char *client, const char *path, const struct schema *schema, bool create) {
    struct backend child = {0};
    return open_bound(&child, client, path, schema, create) && close_backend(&child);
}

// A missing head returns the original reason-7 frame. A present head supplies
// the binary CID for the checked historical read, including its reason bytes.
static bool current_view(struct backend *child, const uint8_t *doc, bool inclusive,
                         struct frame *view) {
    uint8_t command[80] = {42, 1, 28};
    memcpy(command + 3, doc, 40);
    if (!exchange(child, command, 43, view)) return false;
    if (view->size == 2 && view->data[0] == 0 && view->data[1] == 7) return true;
    if (view->size != 105 || view->data[0] != 0 || view->data[1] != 0) return false;
    command[0] = 79;
    command[2] = 29;
    memcpy(command + 43, view->data + 10, 36);
    command[79] = inclusive;
    return exchange(child, command, sizeof(command), view) &&
           view->data[0] == 0 && view->data[1] == 0;
}

static bool reject(enum rest_reject_kind kind, const uint8_t *body, size_t size,
                   struct reply *reply) {
    return vive_rest_reject(kind, body, size, reply->data, sizeof(reply->data),
                            &reply->status, &reply->size);
}

static uint8_t *reply_buffer(struct reply *reply, size_t capacity) {
    if (capacity <= sizeof(reply->data)) return reply->data;
    reply->large = malloc(RESPONSE_HEADER_ROOM + capacity);
    return reply->large ? reply->large + RESPONSE_HEADER_ROOM : NULL;
}

static bool document_error(const struct schema *schema, uint64_t method, const uint8_t *body,
                           size_t size, struct reply *reply) {
    // An integer diagnostic can quote both the complete number and its suffix.
    uint8_t work[2 * NATURAL_HTTP_BODY_MAX + REST_MUTATION_ENTITY], detail[NATURAL_HTTP_BODY_MAX];
    uint64_t expected, actual, length;
    reply->status = 400;
    if (vive_natural_json_field_error(schema->bind + 3, schema->bind_size - 3, body, size,
            method == NATURAL_HTTP_POST, work, sizeof(work), detail, sizeof(detail),
            &expected, &actual, &length)) {
        // A decoded field name can use up to six JSON bytes per input byte.
        size_t capacity = REST_MUTATION_ENTITY + 6 * length;
        uint8_t *out = reply_buffer(reply, capacity);
        if (!out) return reject(REST_INTERNAL, NULL, 0, reply);
        return vive_rest_scalar_error(expected, actual, detail, length, work, sizeof(work),
                                      out, capacity, &reply->size);
    }

    // The original parser can report a context for each of 300 open containers.
    uint8_t entity[NATURAL_JSON_SYNTAX_ENTITY_MAX];
    if (!vive_natural_json_syntax_error(body, size, work, sizeof(work), entity, sizeof(entity),
                                        &reply->size))
        return reject(REST_BAD_JSON, body, size, reply);
    uint8_t *out = reply_buffer(reply, reply->size);
    if (!out) return reject(REST_INTERNAL, NULL, 0, reply);
    memcpy(out, entity, reply->size);
    return true;
}

static bool metadata_reply(const struct schema *schema, const uint8_t *name, size_t length,
                           bool has_name, struct reply *reply) {
    uint8_t work[NATURAL_COLLECTION_METADATA_WORK];
    return vive_natural_collection_metadata(schema->sdl, schema->sdl_size, name, length, has_name,
        reply->data, sizeof(reply->data), work, sizeof(work), &reply->status, &reply->size);
}

enum { BATCH_BEGIN = 31, BATCH_STAGE = 32, BATCH_COMMIT = 33, BATCH_ABORT = 34,
       BATCH_SPAN_BYTES = 5, JSON_OBJECT = 6, BATCH_EXPECT_OBJECT = 8 };

struct staged_create {
    uint8_t wire[180];
};

static bool finish_batch(struct backend *child, uint8_t opcode) {
    uint8_t command[] = {2, 1, opcode};
    struct frame ack;
    return exchange(child, command, sizeof(command), &ack) && ack.size == 2 &&
           ack.data[0] == 0 && ack.data[1] == 0;
}

static bool write_batch(struct backend *child, const struct staged_create *members,
                        size_t count, struct reply *reply) {
    uint8_t begin[] = {4, 1, BATCH_BEGIN, (uint8_t)(count >> 8), (uint8_t)count};
    uint8_t *ids = malloc(40 * count);
    if (!ids) return false;
    struct frame ack;
    bool pending = false, ok = false;
    if (!exchange(child, begin, sizeof(begin), &ack) || ack.size != 2 || ack.data[0]) goto done;
    if (ack.data[1]) {
        // A full journal refuses new records while its existing documents remain readable.
        if (ack.data[1] == 19) ok = reject(REST_INTERNAL, NULL, 0, reply);
        goto done;
    }
    pending = true;
    for (size_t i = 0; i < count; ++i) {
        const uint8_t *wire = members[i].wire;
        if (!exchange(child, wire, 1 + wire[0], &ack) || ack.size != 42 || ack.data[0]) goto done;
        if (ack.data[1] == 8 || ack.data[1] == 20) {
            ok = vive_rest_create_conflict(ack.data[1], ack.data + 2, 40, reply->data,
                                           sizeof(reply->data), &reply->status, &reply->size);
            goto done;
        }
        if (ack.data[1]) goto done;
        memcpy(ids + 40 * i, ack.data + 2, 40);
    }
    size_t capacity = 2 + 43 * count;
    uint8_t *out = reply_buffer(reply, capacity);
    if (!out || !vive_rest_batch_ids(ids, 40 * count, out, capacity, &reply->size)) goto done;
    if (finish_batch(child, BATCH_COMMIT)) {
        pending = false;
        reply->status = 200;
        ok = true;
    }
done:
    if (pending && !finish_batch(child, BATCH_ABORT)) ok = false;
    free(ids);
    return ok;
}

static bool document_batch(struct backend *child, const struct schema *schema, const uint8_t *body,
                           size_t size, struct reply *reply, bool *handled) {
    uint8_t work[NATURAL_HTTP_BODY_MAX];
    // One-byte JSON values separated by commas give the largest member count.
    uint8_t spans[BATCH_SPAN_BYTES * (NATURAL_HTTP_BODY_MAX / 2)];
    uint64_t is_array, count;
    *handled = true;
    if (!vive_natural_json_batch_members(body, size, work, sizeof(work), spans, sizeof(spans),
                                         &is_array, &count))
        return document_error(schema, NATURAL_HTTP_POST, body, size, reply);
    if (!is_array) {
        *handled = false;
        return true;
    }
    if (!count) {
        reply->status = 200;
        return vive_rest_batch_ids(body, 0, reply->data, sizeof(reply->data), &reply->size);
    }
    struct staged_create *members = malloc(count * sizeof(*members));
    if (!members) return false;
    bool ok;
    for (size_t i = 0; i < count; ++i) {
        const uint8_t *span = spans + i * BATCH_SPAN_BYTES;
        size_t start = ((size_t)span[0] << 8) | span[1];
        size_t length = ((size_t)span[2] << 8) | span[3];
        if (span[4] != JSON_OBJECT) {
            reply->status = 400;
            ok = vive_rest_scalar_error(BATCH_EXPECT_OBJECT, span[4], body, 0, work, sizeof(work),
                                        reply->data, sizeof(reply->data), &reply->size);
            goto done;
        }
        uint8_t *wire = members[i].wire;
        uint64_t width;
        if (!vive_natural_json_command(schema->bind, schema->bind_size, body, 0,
                body + start, length, work, sizeof(work), wire + 2, sizeof(members[i].wire) - 2, &width)) {
            ok = document_error(schema, NATURAL_HTTP_POST, body + start, length, reply);
            goto done;
        }
        // The stage wraps the unframed create payload from the checked decoder.
        wire[0] = (uint8_t)(width + 1);
        wire[1] = 1;
        wire[2] = BATCH_STAGE;
    }
    ok = write_batch(child, members, count, reply);
done:
    free(members);
    return ok;
}

static bool document_request(struct backend *child, const struct schema *schema,
                             const struct natural_http_dynamic_request *route,
                             const uint8_t *wire, struct reply *reply) {
    const struct natural_http_request *request = &route->request;
    const uint8_t *doc = wire + request->doc_at, *body = wire + request->body_at;

    if (request->method == NATURAL_HTTP_POST) {
        bool handled;
        if (!document_batch(child, schema, body, request->body_len, reply, &handled)) return false;
        if (handled) return true;
    }
    struct frame prior = {.size = 0}, ack;
    if (request->method != NATURAL_HTTP_POST && !current_view(child, doc, true, &prior))
        return false;
    if (request->method == NATURAL_HTTP_GET ||
        (request->method == NATURAL_HTTP_PATCH && prior.data[1] == 7)) {
        return vive_rest_document_json_with_visibility(schema->bind + 3, schema->bind_size - 3,
            doc, request->doc_len, prior.data + 2, prior.size - 2, route->show_deleted,
            reply->data, sizeof(reply->data), &reply->status, &reply->size);
    }

    uint8_t command[178], work[REST_MUTATION_WORK];
    uint64_t length;
    if (request->method == NATURAL_HTTP_DELETE) {
        command[0] = 42; command[1] = 1; command[2] = 25;
        memcpy(command + 3, doc, 40);
        length = 43;
    } else if (!vive_natural_json_command(schema->bind, schema->bind_size,
            doc, request->doc_len, body, request->body_len, work, sizeof(work),
            command, sizeof(command), &length)) {
        return document_error(schema, request->method, body, request->body_len, reply);
    }
    if (!exchange(child, command, length, &ack)) return false;
    return vive_rest_mutation_reply(request->method, schema->bind, schema->bind_size,
        command, length, ack.data, ack.size, prior.data, prior.size, doc, request->doc_len,
        work, sizeof(work), reply->data, sizeof(reply->data), &reply->status, &reply->size);
}

struct catalog_value {
    const uint8_t *data;
    uint64_t size;
};

static bool catalog_value(const uint8_t *wire, uint8_t *decoded, size_t at, size_t size,
                          struct catalog_value *value) {
    if (!at) return true;
    value->data = decoded + at;
    return vive_natural_http_query_name(wire + at, size, decoded + at, size, &value->size);
}

static bool catalog_equal(struct catalog_value value, const uint8_t *text, size_t size) {
    return value.size == size && !memcmp(value.data, text, size);
}

static bool lookup_collections(struct application *app,
                               const struct natural_http_dynamic_request *route,
                               const uint8_t *wire, struct reply *reply) {
    uint8_t decoded[NATURAL_HTTP_HEAD_MAX];
    struct catalog_value name = {0}, version = {0}, collection = {0};
    if (!catalog_value(wire, decoded, route->selector_at, route->selector_len, &name) ||
        !catalog_value(wire, decoded, route->request.version_id_at, route->request.version_id_len, &version) ||
        !catalog_value(wire, decoded, route->collection_id_at, route->collection_id_len, &collection))
        return reject(REST_BAD_REQUEST, NULL, 0, reply);
    uint64_t kind;
    if (!vive_catalog_lookup_kind(name.data != NULL, version.data != NULL, collection.data != NULL,
                                  route->get_inactive, &kind)) return false;
    struct collection *first = app->registry.fd < 0 ? &app->fixed : app->registry.first;
    reply->status = 200;
    if (kind != CATALOG_ALL) {
        bool found_version = false;
        for (struct collection *entry = first; entry; entry = entry->next) {
            // The genesis metadata emitter uses the exact 59-byte binding text for both IDs.
            const uint8_t *id = entry->schema.bind + 4;
            if (version.data && !catalog_equal(version, id, 59)) continue;
            found_version = true;
            if (kind == CATALOG_COLLECTION && !catalog_equal(collection, id, 59)) continue;
            if (name.data && !catalog_equal(name, entry->schema.name, entry->schema.name_size)) continue;
            memcpy(reply->data, entry->metadata, entry->metadata_size);
            reply->size = entry->metadata_size;
            return true;
        }
        if (kind == CATALOG_VERSION && !found_version) {
            size_t capacity = 90 + 6 * version.size;
            uint8_t *json = reply_buffer(reply, capacity);
            reply->status = 404;
            return json && vive_catalog_version_missing(version.data, version.size, json, capacity, &reply->size);
        }
        return vive_natural_collection_list_start(reply->data, sizeof(reply->data), &reply->size);
    }
    size_t capacity = 3;
    for (struct collection *entry = first; entry; entry = entry->next)
        capacity += entry->metadata_size;
    uint8_t *json = reply_buffer(reply, capacity);
    if (!json) return reject(REST_INTERNAL, NULL, 0, reply);
    if (!vive_natural_collection_list_start(json, capacity, &reply->size)) return false;
    for (struct collection *entry = first; entry; entry = entry->next) {
        uint64_t next;
        if (!vive_natural_collection_list_append(entry->metadata, entry->metadata_size, json,
                                                  capacity, reply->size, &next)) return false;
        reply->size = next;
    }
    return true;
}

static bool inactive_option_error(const struct natural_http_dynamic_request *route,
                                  const uint8_t *wire, struct reply *reply) {
    static const char prefix[] = "{\"error\":\"strconv.ParseBool: parsing ";
    static const char suffix[] = ": invalid syntax\"}\n";
    uint8_t value[NATURAL_HTTP_HEAD_MAX];
    uint64_t length, end;
    if (!vive_natural_http_query_name(wire + route->selector_at, route->selector_len,
                                      value, sizeof(value), &length)) return false;
    size_t capacity = sizeof(prefix) + sizeof(suffix) + 4 + 12 * length;
    uint8_t *out = reply_buffer(reply, capacity);
    if (!out) return false;
    memcpy(out, prefix, sizeof(prefix) - 1);
    if (!vive_natural_http_query_quote(value, length, out, capacity - sizeof(suffix),
                                       sizeof(prefix) - 1, &end)) return false;
    memcpy(out + end, suffix, sizeof(suffix) - 1);
    reply->status = 400;
    reply->size = end + sizeof(suffix) - 1;
    return true;
}

struct declaration {
    const uint8_t *text, *name;
    size_t size, name_size;
};

static bool declares(const struct declaration *declarations, size_t count,
                     const uint8_t *name, size_t size) {
    for (size_t i = 0; i < count; ++i)
        if (declarations[i].name_size == size && !memcmp(declarations[i].name, name, size))
            return true;
    return false;
}

enum { SCHEMA_ERROR_BYTES = 120 }; // Stock message with two 31-byte identifiers.

static bool append_schema_error(struct reply *reply, size_t capacity, const uint8_t *entity,
                                uint64_t size, uint64_t status) {
    uint8_t *out = reply->large ? reply->large + RESPONSE_HEADER_ROOM : reply_buffer(reply, capacity);
    if (!out || !vive_natural_collection_error_append(entity, size, out, capacity,
                                                       reply->size, &reply->size)) return false;
    if (!reply->status) reply->status = status;
    return true;
}

static bool append_conflict(struct reply *reply, size_t capacity, const uint8_t *name, size_t size) {
    uint8_t entity[SCHEMA_ERROR_BYTES];
    uint64_t status, written;
    return vive_natural_collection_name_conflict(name, size, entity, sizeof(entity), &status, &written) &&
           append_schema_error(reply, capacity, entity, written, status);
}

static bool schema_diagnostics(struct registry *registry, const struct declaration *declarations,
                               size_t count, struct reply *reply) {
    // At most one name conflict per input and two missing field kinds per declaration.
    size_t capacity = count * 3 * SCHEMA_ERROR_BYTES;
    for (size_t i = 0; i < count; ++i) {
        const struct declaration *d = &declarations[i];
        if (declares(declarations, i, d->name, d->name_size) &&
            !append_conflict(reply, capacity, d->name, d->name_size)) return false;
    }
    // The registry already walks active collections in VersionID text order.
    for (const struct collection *c = registry->first; c; c = c->next)
        if (declares(declarations, count, c->schema.name, c->schema.name_size) &&
            !append_conflict(reply, capacity, c->schema.name, c->schema.name_size)) return false;

    for (size_t i = 0; i < count; ++i) {
        const struct declaration *d = &declarations[i];
        struct field_error {
            char name[32];
            uint8_t entity[SCHEMA_ERROR_BYTES];
            uint64_t size, status;
        } errors[2];
        size_t n = 0;
        for (size_t field = 0; field < 2; ++field) {
            uint64_t name_at, name_size, kind_at, kind_size;
            struct field_error *e = &errors[n];
            if (!vive_natural_collection_unknown_type(d->text, d->size, 0, field,
                    e->entity, sizeof(e->entity), &name_at, &name_size, &kind_at, &kind_size,
                    &e->status, &e->size)) continue;
            const uint8_t *kind = d->text + kind_at;
            if (declares(declarations, count, kind, kind_size) || registry_find(registry, kind, kind_size))
                continue;
            memcpy(e->name, d->text + name_at, name_size);
            e->name[name_size] = 0;
            ++n;
        }
        bool reverse = n == 2 && strcmp(errors[0].name, errors[1].name) > 0;
        for (size_t field = 0; field < n; ++field) {
            const struct field_error *e = &errors[reverse ? n - field - 1 : field];
            if (!append_schema_error(reply, capacity, e->entity, e->size, e->status)) return false;
        }
    }
    return true;
}

static bool publish_collections(struct application *app, const struct declaration *declarations,
                                size_t count, struct reply *reply) {
    struct prepared { struct schema schema; struct reply metadata; };
    struct prepared *items = calloc(count, sizeof(*items));
    if (!items) return false;
    struct registry_member members[count];
    size_t capacity = 3;
    bool ok = false;
    for (size_t i = 0; i < count; ++i) {
        struct schema *schema = &items[i].schema;
        struct reply *metadata = &items[i].metadata;
        schema->sdl_size = declarations[i].size;
        memcpy(schema->sdl, declarations[i].text, schema->sdl_size);
        if (!check_schema(schema)) {
            ok = vive_natural_collection_invalid(reply->data, sizeof(reply->data), &reply->status, &reply->size);
            goto done;
        }
        if (!metadata_reply(schema, schema->name, schema->name_size, true, metadata)) goto done;
        members[i] = (struct registry_member){schema, metadata->data, metadata->size};
        capacity += metadata->size;
    }
    uint8_t *out = reply_buffer(reply, capacity);
    if (!out || !vive_natural_collection_list_start(out, capacity, &reply->size)) goto done;
    for (size_t i = 0; i < count; ++i)
        if (!vive_natural_collection_list_append(members[i].metadata, members[i].metadata_size,
                                                 out, capacity, reply->size, &reply->size)) goto done;
    reply->status = 200;
    app->active = NULL;
    ok = close_backend(&app->child) && registry_create_many(&app->registry, members, count, app->client, check_store);
done:
    free(items);
    return ok;
}

static bool register_collections(struct application *app, const uint8_t *sdl, size_t length,
                                 struct reply *reply) {
    if (app->registry.fd < 0) return reject(REST_BAD_REQUEST, NULL, 0, reply);
    // Every declaration consumes at least the bytes in "type A{x:B}".
    struct declaration declarations[length / (sizeof("type A{x:B}") - 1) + 1];
    size_t count = 0, at = 0;
    do {
        uint64_t next, name_at, name_size;
        if (!vive_natural_sdl_declaration(sdl, length, at, &next, &name_at, &name_size))
            return vive_natural_collection_invalid(reply->data, sizeof(reply->data), &reply->status, &reply->size);
        declarations[count++] = (struct declaration){sdl + at, sdl + name_at, next - at, name_size};
        at = next;
    } while (at < length);
    if (!schema_diagnostics(&app->registry, declarations, count, reply)) return false;
    if (reply->size) return true;
    return publish_collections(app, declarations, count, reply);
}

static bool dispatch(struct application *app, const struct natural_http_dynamic_request *route,
                     const uint8_t *wire, struct reply *reply) {
    if (route->request.method == NATURAL_HTTP_BAD_INACTIVE)
        return inactive_option_error(route, wire, reply);
    if (route->request.method == NATURAL_HTTP_COLLECTION_LOOKUP)
        return lookup_collections(app, route, wire, reply);
    if (route->request.method == NATURAL_HTTP_COLLECTION_REGISTER)
        return register_collections(app, wire + route->request.body_at, route->request.body_len, reply);
    const uint8_t *name = wire + route->collection_at;
    const struct schema *schema = &app->fixed.schema;
    if (app->registry.fd >= 0) {
        struct collection *entry = registry_find(&app->registry, name, route->collection_len);
        if (!entry) return reject(REST_NO_COLLECTION, NULL, 0, reply);
        if (entry != app->active) {
            app->active = NULL;
            if (!close_backend(&app->child) ||
                !open_bound(&app->child, app->client, entry->store, &entry->schema, false)) return false;
            app->active = entry;
        }
        schema = &entry->schema;
    } else if (route->collection_len != schema->name_size || memcmp(name, schema->name, schema->name_size)) {
        return reject(REST_NO_COLLECTION, NULL, 0, reply);
    }
    return document_request(&app->child, schema, route, wire, reply);
}

static bool serve_connection(int fd, struct application *app) {
    enum { DEADLINE_MS = 5000 };
    uint8_t wire[NATURAL_HTTP_REQUEST_MAX];
    struct natural_http_dynamic_request request;
    struct reply reply = {0};
    ssize_t received = natural_http_receive_dynamic(fd, wire, sizeof(wire), &request, DEADLINE_MS);
    bool ok = received < 0 ? reject(REST_BAD_REQUEST, NULL, 0, &reply)
                           : dispatch(app, &request, wire, &reply);
    if (!ok) {
        free(reply.large);
        reply.large = NULL;
        if (!reject(REST_INTERNAL, NULL, 0, &reply)) return false;
    }
    uint64_t header;
    if (!vive_natural_http_response_header(reply.status, reply.size, wire, RESPONSE_HEADER_ROOM, &header)) {
        free(reply.large);
        return false;
    }
    uint8_t *packet = wire;
    if (reply.large) {
        packet = reply.large + RESPONSE_HEADER_ROOM - header;
        memcpy(packet, wire, header);
    } else {
        memcpy(packet + header, reply.data, reply.size);
    }
    // One send deadline covers the whole response, including a large collection list.
    natural_http_send(fd, packet, header + reply.size, DEADLINE_MS);
    free(reply.large);
    return ok;
}

int main(int argc, char **argv) {
    if (argc != 5 || !argv[4][0] || strspn(argv[4], "0123456789") != strlen(argv[4])) {
        fprintf(stderr, "usage: %s SDL_FILE STORE TYPED_CLIENT PORT\n"
                        "       %s --directory DIR TYPED_CLIENT PORT\n", argv[0], argv[0]);
        return 2;
    }
    unsigned long port = strtoul(argv[4], NULL, 10);
    if (port > UINT16_MAX) return 2;
    bool directory = strcmp(argv[1], "--directory") == 0;
    struct application app = {.registry.fd = -1, .client = argv[3]};
    if (!directory && (!rest_read_schema(argv[1], &app.fixed.schema) || !registry_read_metadata(&app.fixed))) {
        fputs("unsupported scalar SDL\n", stderr);
        return 1;
    }
    uint16_t actual_port;
    listener = natural_http_listen((uint16_t)port, &actual_port);
    if (listener < 0) { perror("loopback listener"); return 1; }
    signal(SIGPIPE, SIG_IGN);
    bool ok = directory ? registry_open(&app.registry, argv[2], app.client, check_store)
                        : open_bound(&app.child, app.client, argv[2], &app.fixed.schema, true);
    if (ok) {
        struct sigaction action = {.sa_handler = stop};
        sigemptyset(&action.sa_mask);
        sigaction(SIGINT, &action, NULL);
        sigaction(SIGTERM, &action, NULL);
        printf("http://127.0.0.1:%u\n", (unsigned)actual_port);
        fflush(stdout);
        while (!stopping && ok) {
            int fd = natural_http_accept(listener);
            if (fd < 0) { ok = stopping != 0; break; }
            ok = serve_connection(fd, &app);
            close(fd);
        }
    } else {
        fputs(directory ? "collection directory unavailable or invalid\n"
                        : "canonical store unavailable or its SDL binding differs\n", stderr);
    }
    if (listener >= 0) close(listener);
    bool closed = close_backend(&app.child);
    registry_close(&app.registry);
    return ok && closed ? 0 : 1;
}
