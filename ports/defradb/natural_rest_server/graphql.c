// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#define _POSIX_C_SOURCE 200809L
#include "application.h"
#include "point_plan.h"
#include "../natural_graphql_point/point.h"
#include "../natural_graphql_point/request.h"
#include "../natural_rest/reply.h"

#include <stdlib.h>
#include <string.h>

static bool write_name(FILE *out, struct point_name name) {
    return fprintf(out, "\"%.*s\":", (int)name.size, (const char *)name.data) >= 0;
}

static bool same_name(struct point_name a, struct point_name b) {
    return a.size == b.size && !memcmp(a.data, b.data, a.size);
}

static bool write_row(FILE *out, const struct point_plan *root, const uint8_t *doc, const struct frame *view) {
    const struct schema *schema = &root->collection->schema;
    if (fputc('{', out) == EOF) return false;
    for (size_t i = 0; i < root->field_count; ++i) {
        const struct point_field *field = &root->fields[i];
        if (i && same_name(field->response, root->fields[i - 1].response)) continue;
        if (i && fputc(',', out) == EOF) return false;
        if (!write_name(out, field->response)) return false;
        // Each of the 64 text bytes can expand to one six-byte JSON escape.
        uint8_t value[6 * 64 + 2];
        uint64_t written;
        if (!vive_graphql_point_value(schema->bind + 3, schema->bind_size - 3,
                schema->name, schema->name_size, doc, 40, view->data + 2, view->size - 2,
                field->selection, value, sizeof(value), 0, &written) ||
            fwrite(value, 1, written, out) != written) return false;
    }
    return fputc('}', out) != EOF;
}

struct collection_row {
    struct collection_row *next;
    uint8_t doc[40];
    struct frame view;
};

static bool collect_rows(struct backend *child, bool inclusive, struct collection_row *heads[2]) {
    // Each successful page carries the next big-endian journal cursor and up to six DocIDs.
    uint8_t request[11] = {10, 1, 36};
    struct collection_row **tail[2] = {&heads[0], &heads[1]};
    for (;;) {
        struct frame page;
        if (!rest_backend_exchange(child, request, sizeof(request), &page) || page.size < 10 ||
            page.data[0] || page.data[1] || (page.size - 10) % 40) return false;
        if (page.size == 10) return true;
        memcpy(request + 3, page.data + 2, 8);
        for (size_t offset = 10; offset < page.size; offset += 40) {
            const uint8_t *doc = page.data + offset;
            struct frame view;
            if (!rest_current_view(child, doc, inclusive, &view)) return false;
            if (view.size == 2) continue;
            struct collection_row *row = malloc(sizeof(*row));
            if (!row) return false;
            memcpy(row->doc, doc, sizeof(row->doc));
            row->view = view;
            row->next = NULL;
            unsigned stream = view.data[2] != 0;
            *tail[stream] = row;
            tail[stream] = &row->next;
        }
    }
}

static bool write_scan(FILE *out, struct backend *child, const struct point_plan *root) {
    struct collection_row *heads[2] = {0};
    bool ok = collect_rows(child, root->flags & VIVE_POINT_ROOT_SHOW_DELETED, heads), first = true;
    while (ok && (heads[0] || heads[1])) {
        uint64_t selected;
        ok = vive_graphql_point_scan_stream(heads[0] ? heads[0]->doc : NULL, heads[0] ? 40 : 0,
                                            heads[1] ? heads[1]->doc : NULL, heads[1] ? 40 : 0, &selected);
        if (!ok) break;
        struct collection_row *row = heads[selected];
        ok = (first || fputc(',', out) != EOF) && write_row(out, root, row->doc, &row->view);
        first = false;
        heads[selected] = row->next;
        free(row);
    }
    for (size_t i = 0; i < 2; ++i) {
        while (heads[i]) {
            struct collection_row *row = heads[i];
            heads[i] = row->next;
            free(row);
        }
    }
    return ok;
}

static bool write_point(FILE *out, struct application *app, const struct point_plan *root) {
    if (app->registry.fd >= 0 && !rest_activate_collection(app, root->collection)) return false;
    if (root->flags & VIVE_POINT_ROOT_SCAN) return write_scan(out, &app->child, root);
    struct frame view;
    if (!rest_current_view(&app->child, root->doc, root->flags & VIVE_POINT_ROOT_SHOW_DELETED, &view))
        return false;
    return view.size == 2 || write_row(out, root, root->doc, &view);
}

static bool write_data(FILE *out, struct application *app, const struct point_plan *root) {
    return fputs("{\"data\":{", out) != EOF && write_name(out, root->response) &&
           fputc('[', out) != EOF && ((root->flags & VIVE_POINT_ROOT_EMPTY_ID) || write_point(out, app, root)) &&
           fputs("]}}\n", out) != EOF;
}

static bool unsupported(struct reply *reply) {
    return vive_rest_reject(REST_BAD_REQUEST, NULL, 0, reply->data, sizeof(reply->data),
                            &reply->status, &reply->size);
}

bool rest_graphql_request(struct application *app, const uint8_t *body, size_t size, struct reply *reply) {
    uint8_t work[VIVE_POINT_REQUEST_WORK_MAX], frames[VIVE_POINT_REQUEST_PLAN_MAX];
    uint64_t written, status;
    if (!vive_graphql_point_request(body, size, work, sizeof(work), frames, sizeof(frames), &written, &status))
        return false;
    if (status != VIVE_POINT_REQUEST_READY) return unsupported(reply);

    struct point_plan plan = {0};
    if (!point_plan_open(&plan, frames, written)) return false;
    char *errors = NULL, *packet = NULL;
    size_t error_size = 0, error_count = 0, packet_size = 0;
    FILE *messages = open_memstream(&errors, &error_size);
    enum point_plan_status validation = POINT_PLAN_INTERNAL;
    if (messages) {
        struct registry *registry = app->registry.fd >= 0 ? &app->registry : NULL;
        validation = point_plan_validate(&plan, registry, registry ? NULL : &app->fixed, messages, &error_count);
        if (fclose(messages)) validation = POINT_PLAN_INTERNAL;
    }
    bool ok = false;
    if (validation == POINT_PLAN_UNSUPPORTED) {
        ok = unsupported(reply);
    } else if (validation == POINT_PLAN_VALID) {
        FILE *out = open_memstream(&packet, &packet_size);
        if (out) {
            static const uint8_t header_room[RESPONSE_HEADER_ROOM] = {0};
            ok = fwrite(header_room, 1, sizeof(header_room), out) == sizeof(header_room);
            if (ok && error_count)
                ok = fputs("{\"errors\":[", out) != EOF && fwrite(errors, 1, error_size, out) == error_size &&
                     fputs("],\"data\":null}\n", out) != EOF;
            else if (ok)
                ok = write_data(out, app, &plan);
            if (fclose(out)) ok = false;
            if (ok) {
                reply->large = (uint8_t *)packet;
                reply->size = packet_size - RESPONSE_HEADER_ROOM;
                reply->status = 200;
            } else {
                free(packet);
            }
        }
    }
    free(errors);
    free(plan.fields);
    return ok;
}
