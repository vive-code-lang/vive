// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Compile once as C beside the generated package workers.
#include <Python.h>
#include <structmember.h>
#include <string.h>
#include "package.h"
#include "vive_core.h"

// With VV_PY_PROBE as the row macro a nonempty catalog starts with ",1,".
// An absent catalog stays unexpanded.
#define VV_PY_PROBE(...) ,1,
#define VV_PY_SECOND(first, second, ...) second
#define VV_PY_PRESENT(...) VV_PY_SECOND(__VA_ARGS__, 0, 0)
// The generated declaration guard is empty for a present worker.
// An absent guard remains an identifier after macro expansion.
#define VV_PY_DEFINED_ ,1,
#define VV_PY_EXPORT_(guard) VV_PY_PRESENT(VV_PY_DEFINED_##guard)
#define VV_PY_EXPORT(guard) VV_PY_EXPORT_(guard)
#define VV_PY_IF_0(...)
#define VV_PY_IF_1(...) __VA_ARGS__
#define VV_PY_IF_(n) VV_PY_IF_##n
#define VV_PY_IF(n) VV_PY_IF_(n)
#define VV_PY_WITH(key, kind) VV_PY_IF(VV_PY_EXPORT(VV_HOST_API_vive_##key##_##kind))

#define VV_PY_OPTIONAL(table, use) VV_PY_IF(VV_PY_PRESENT(table(VV_PY_PROBE)))(table(use))

#ifndef VIVE_PY_PREFIX
#define VIVE_PY_PREFIX PY
#endif
#define VV_PY_CATALOG_(prefix, kind) VIVE_CODES_##prefix##_##kind
#define VV_PY_CATALOG(prefix, kind) VV_PY_CATALOG_(prefix, kind)
#define VV_PY_MEMBERS(kind, use) VV_PY_OPTIONAL(VV_PY_CATALOG(VIVE_PY_PREFIX, kind), use)

#define VIVE_PY_MODULE VV_PY_CATALOG(VIVE_PY_PREFIX, MODULE)
#define VIVE_PY_TYPES VV_PY_CATALOG(VIVE_PY_PREFIX, TYPES)

static inline uint64_t handle(PyObject *object) {
    return (uintptr_t)object;
}

// A checked export can refuse without setting a Python exception.
static int refused(void) {
    if (!PyErr_Occurred())
        PyErr_SetString(PyExc_RuntimeError, "Vive call refused");
    return -1;
}

#define VV_PY_CALL(handler, worker) \
    static PyObject *handler(PyObject *self, PyObject *args, PyObject *kw) { \
        uint64_t result; \
        if (worker(handle(self), handle(args), handle(kw), &result)) \
            return (PyObject *)(uintptr_t)result; \
        refused(); \
        return NULL; \
    }
#define VV_PY_METHOD_DEF(handler, label, doc) \
    {label, (PyCFunction)(void (*)(void))handler, METH_VARARGS | METH_KEYWORDS, doc}
#define VV_PY_FUNCTION(name, tag, label, doc) VV_PY_CALL(method_##name, vive_##name)
#define VV_PY_DESCRIPTOR(name, tag, label, doc) VV_PY_METHOD_DEF(method_##name, label, doc),

#define VV_PY_HAS(kind) VV_PY_PRESENT(VV_PY_CATALOG(VIVE_PY_PREFIX, kind)(VV_PY_PROBE))
#if VV_PY_HAS(CALLBACKS)
#include "objects.h"
// CPython keeps self alive and borrows the method definition.
#define VV_PY_CALLBACK(name, tag, label, doc) \
    VV_PY_CALL(callback_##name, vive_##name) \
    static PyMethodDef bound_##name = VV_PY_METHOD_DEF(callback_##name, label, doc);
VV_PY_MEMBERS(CALLBACKS, VV_PY_CALLBACK)

#define VV_PY_BIND(name, tag, label, doc) case tag: return PyCFunction_NewEx(&bound_##name, self, NULL);
PyObject *vive_cpython_bind(PyObject *self, uint64_t key) {
    if (!self) return NULL;
    switch (key) {
        VV_PY_MEMBERS(CALLBACKS, VV_PY_BIND)
        default: return NULL;
    }
}
#endif

#if !defined(VIVE_PY_ATTACH) && (VV_PY_HAS(TYPES) || VV_PY_HAS(GLOBALS))
#include "objects.h"
#define VV_PY_INDEX(key, tag, label, doc, init_doc) index_##key,
enum { VV_PY_MEMBERS(TYPES, VV_PY_INDEX) family_count };
// Keep the original registered types for class factories. A module's public
// attributes can be rebound, and class names can change after registration.
static PyModuleDef module_spec;
#define VV_PY_GLOBAL_INDEX(key, tag) global_##key,
enum { VV_PY_MEMBERS(GLOBALS, VV_PY_GLOBAL_INDEX) global_count };
enum { registry_count = family_count + global_count };
typedef struct { PyObject *items[registry_count]; bool active; } registry;

static int visit_types(PyObject *module, visitproc visit, void *arg) {
    registry *table = PyModule_GetState(module);
    if (table)
        for (size_t i = 0; i < registry_count; i++) Py_VISIT(table->items[i]);
    return 0;
}

static int clear_types(PyObject *module) {
    registry *table = PyModule_GetState(module);
    if (table) {
        table->active = false;
        for (size_t i = 0; i < registry_count; i++) Py_CLEAR(table->items[i]);
    }
    return 0;
}

static void free_types(void *module) { clear_types((PyObject *)module); }

#define VV_MODULE_SIZE sizeof(registry)
#define VV_MODULE_HOOKS visit_types, clear_types, free_types

static registry *registry_for(PyObject *context) {
    if (!context) return NULL;
    PyObject *module = context;
    if (PyModule_Check(context)) {
        if (PyModule_GetDef(module) != &module_spec) return NULL;
    } else {
#if VV_PY_HAS(TYPES)
        PyTypeObject *type = PyType_Check(context) ? (PyTypeObject *)context : Py_TYPE(context);
        module = PyType_GetModuleByDef(type, &module_spec);
        if (!module) return NULL;
#else
        return NULL;
#endif
    }
    registry *table = PyModule_GetState(module);
    return table && table->active ? table : NULL;
}

#define VV_PY_GLOBAL(key, tag) case tag: return &table->items[family_count + global_##key];
static PyObject **global_item(PyObject *context, uint64_t tag) {
    registry *table = registry_for(context);
    if (!table) return NULL;
    switch (tag) {
        VV_PY_MEMBERS(GLOBALS, VV_PY_GLOBAL)
        default: return NULL;
    }
}

bool vive_cpython_set_global(PyObject *context, uint64_t tag, PyObject *value) {
    PyObject **slot = global_item(context, tag);
    if (!slot || !value) return false;
    Py_XSETREF(*slot, Py_NewRef(value));
    return true;
}

PyObject *vive_cpython_global(PyObject *context, uint64_t tag) {
    PyObject **slot = global_item(context, tag);
    return slot ? Py_XNewRef(*slot) : NULL;
}

#else
#define VV_MODULE_SIZE 0
#define VV_MODULE_HOOKS NULL, NULL, NULL
#endif

#if !defined(VIVE_PY_ATTACH) && VV_PY_HAS(TYPES)
typedef bool (*initialize)(vv_slot_state *, uint64_t, uint64_t, uint64_t);
typedef bool (*cleanup)(vv_slot_state *);

typedef struct {
    const char *label;
    PyType_Spec *spec;
    PyMethodDef *methods;
    cleanup close;
} family;

// An optional sparse catalog relates derived classes to their native
// parents. All classes in a chain use the same kind of slot store.
static const family families[family_count];

#define VV_PY_PARENT(key, id, tag) case index_##key: return &families[tag];
static const family *parent_of(const family *child) {
    switch (child - families) {
        VV_PY_MEMBERS(BASES, VV_PY_PARENT)
        default: return NULL;
    }
}

static bool is_family(const family *child, const family *parent) {
    for (; child; child = parent_of(child))
        if (child == parent) return true;
    return false;
}

static PyTypeObject *registered_type(PyObject *context, const family *owner) {
    registry *table = registry_for(context);
    return table ? (PyTypeObject *)table->items[owner - families] : NULL;
}

// Per-class native layout. CPython 3.12 reserves this data in the metaclass.
typedef struct {
    const family *bases[family_count + 1];
} layout;

typedef struct {
    vv_slot_state state;
    const family *base;
    enum { empty, busy, ready } phase;
} store;

typedef struct {
    PyObject_HEAD
    PyObject *weakrefs;
    store first;
    store *rest;
} instance;

#define VV_EACH_STORE(self, s) \
    for (store *s = &(self)->first; s && s->base; s = s == &(self)->first ? (self)->rest : s + 1)

static store *find_store(instance *self, const family *base, bool derived) {
    VV_EACH_STORE(self, s)
        if (derived ? is_family(s->base, base) : s->base == base) return s;
    return NULL;
}

static vv_slot_state *ready_store(PyObject *self, const family *base) {
    store *s = find_store((instance *)self, base, true);
    return s && s->phase == ready ? &s->state : NULL;
}

static void clear(store *object, PyTypeObject *owner) {
    PyObject *type, *value, *trace;
    // Resident finalizers can call Python. Preserve the original exception.
    PyErr_Fetch(&type, &value, &trace);
    object->phase = busy;
    if (object->base->close && !object->state.failed && !object->base->close(&object->state)) {
        refused();
        PyErr_WriteUnraisable((PyObject *)owner);
    }
    vv_slot_state_dispose(&object->state);
    object->phase = empty;
    PyErr_Restore(type, value, trace);
}

static int construct(PyObject *self, PyObject *args, PyObject *kw,
                     initialize init, const family *base) {
    store *object = find_store((instance *)self, base, false);
    if (!object) return refused();
    // Reinitialization must not replace a live store, even from a callback.
    if (object->phase == ready) return 0;
    if (object->phase == busy) return refused();
    object->phase = busy;
    if (init(&object->state, handle(self), handle(args), handle(kw))) {
        object->phase = ready;
        return 0;
    }
    clear(object, Py_TYPE(self));
    return refused();
}

static const family *method_family(PyCFunctionWithKeywords);
static PyObject *allocate(PyTypeObject *, PyObject *, PyObject *);

static void destroy(PyObject *self) {
    instance *object = (instance *)self;
    PyTypeObject *type = Py_TYPE(self);
    VV_EACH_STORE(object, s)
        if (s->phase == ready) clear(s, type);
    PyMem_Free(object->rest);
    // CPython weak references cannot revive an instance with zero references.
    if (object->weakrefs) PyObject_ClearWeakRefs(self);
    type->tp_free(self);
    Py_DECREF(type);
}

#define VV_PY_METHOD(name, tag, label, doc) \
    static PyObject *method_##name(PyObject *self, PyObject *args, PyObject *kw) { \
        vv_slot_state *state = ready_store(self, method_family(method_##name)); \
        uint64_t result; \
        if (state && vive_##name(state, handle(self), handle(args), handle(kw), &result)) \
            return (PyObject *)(uintptr_t)result; \
        refused(); \
        return NULL; \
    }
static PyMemberDef offsets[] = {
    {"__weaklistoffset__", T_PYSSIZET, offsetof(instance, weakrefs), READONLY, NULL}, {0}
};

static int publish_type(PyObject *base, PyObject *module, const family *info) {
    registry *table = PyModule_GetState(module);
    PyObject **slot = &table->items[info - families];
    if (*slot == Py_None) {
        PyErr_Format(PyExc_TypeError, "cyclic class relationship at %s", info->label);
        return -1;
    }
    if (*slot) return 0;
    const family *parent = parent_of(info);
    if (parent) {
        *slot = Py_NewRef(Py_None);
        if (publish_type(base, module, parent) < 0) return -1;
        base = table->items[parent - families];
    }
    PyObject *type = PyType_FromMetaclass(Py_TYPE(base), module, info->spec, base);
    if (!type) return -1;
    layout *decl = PyObject_GetTypeData(type, Py_TYPE(base));
    decl->bases[0] = info;
    // Installing the descriptor through the type populates its special method slot.
    for (PyMethodDef *m = info->methods; m->ml_name; ++m) {
        PyObject *desc = PyDescr_NewMethod((PyTypeObject *)type, m);
        if (!desc || PyObject_SetAttrString(type, m->ml_name, desc) < 0) {
            Py_XDECREF(desc);
            Py_DECREF(type);
            return -1;
        }
        Py_DECREF(desc);
    }
    if (PyModule_AddObjectRef(module, info->label, type) < 0) {
        Py_DECREF(type);
        return -1;
    }
    Py_XSETREF(*slot, type);
    return 0;
}

static int no_constructor(PyObject *self, PyObject *args, PyObject *kw) {
    PyErr_Format(PyExc_TypeError, "%s: No constructor defined!", Py_TYPE(self)->tp_name);
    return -1;
}

#define VV_PY_INITIALIZER(key) \
    static PyObject *method_##key##_init(PyObject *self, PyObject *args, PyObject *kw) { \
        if (construct(self, args, kw, vive_##key##_init, &families[index_##key]) < 0) return NULL; \
        Py_RETURN_NONE; \
    }

#define VV_PY_PATH(name, tag, path, doc) path
#define VV_PY_TYPE(key, tag, label, doc, init_doc) \
    VV_PY_OPTIONAL(VIVE_CODES_##key##_METHODS, VV_PY_METHOD) \
    VV_PY_WITH(key, init)(VV_PY_INITIALIZER(key)) \
    static PyMethodDef methods_##key[] = { \
        VV_PY_WITH(key, init)(VV_PY_DESCRIPTOR(key##_init, 0, "__init__", init_doc)) \
        VV_PY_OPTIONAL(VIVE_CODES_##key##_METHODS, VV_PY_DESCRIPTOR) {0}}; \
    static PyType_Slot slots_##key[] = { \
        {Py_tp_new, allocate}, {Py_tp_dealloc, destroy}, {Py_tp_init, no_constructor}, \
        {Py_tp_doc, sizeof(doc) > 1 ? doc : NULL}, {0, NULL} \
    }; \
    static PyType_Spec spec_##key = {VIVE_PY_MODULE(VV_PY_PATH) "." label, \
        0, 0, Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE, slots_##key};

VIVE_PY_TYPES(VV_PY_TYPE)

#define VV_PY_FAMILY_INFO(key, tag, label, doc, init_doc) \
    {label, &spec_##key, methods_##key, VV_PY_WITH(key, clear)(vive_##key##_clear)},
static const family families[family_count] = {VIVE_PY_TYPES(VV_PY_FAMILY_INFO)};

// Every method has a statically known family. The compiler can fold this
// constant argument without runtime dictionary or type lookups.
#define VV_PY_MATCH(name, tag, label, doc) if (call == method_##name) return base;
#define VV_PY_FAMILY(key, tag, label, doc, init_doc) \
    { const family *base = &families[index_##key]; VV_PY_OPTIONAL(VIVE_CODES_##key##_METHODS, VV_PY_MATCH) }

static const family *method_family(PyCFunctionWithKeywords call) {
    VIVE_PY_TYPES(VV_PY_FAMILY)
    return NULL;
}

// The immutable storage base fixes its metaclass, which owns the extra
// class data. An unrelated class can share the metaclass without this layout.
static PyTypeObject *metaclass(PyTypeObject *type) {
    for (PyTypeObject *t = type; t; t = t->tp_base)
        if (t->tp_dealloc == destroy && (t->tp_flags & Py_TPFLAGS_IMMUTABLETYPE))
            return Py_TYPE(t);
    return NULL;
}

// The caller holds the GIL and a strong reference to the receiver
// throughout this loan. A Python attribute cannot supply a native store.
const vv_slot_state *vive_cpython_borrow(PyObject *object, uint64_t family_tag) {
    if (family_tag >= family_count || !object || !metaclass(Py_TYPE(object))) return NULL;
    const family *wanted = &families[family_tag];
    PyTypeObject *type = registered_type(object, wanted);
    if (!type || !PyObject_TypeCheck(object, type)) return NULL;
    return ready_store(object, wanted);
}

#define VV_PY_GETTER(name, id, tag, label, doc) \
    static PyObject *get_##name(PyObject *self, PyObject *unused) { \
        (void)unused; \
        vv_slot_state *state = ready_store(self, &families[tag]); \
        uint64_t value; \
        if (state && vive_##name(state, handle(self), &value)) \
            return (PyObject *)(uintptr_t)value; \
        refused(); \
        return NULL; \
    }
#define VV_PY_SETTER(name, id, tag, label, doc) \
    static PyObject *set_##name(PyObject *self, PyObject *value) { \
        vv_slot_state *state = ready_store(self, &families[tag]); \
        if (state && vive_##name##_set(state, handle(self), handle(value))) \
            Py_RETURN_NONE; \
        refused(); \
        return NULL; \
    }

VV_PY_MEMBERS(READ_ONLY, VV_PY_GETTER)
VV_PY_MEMBERS(PROPERTIES, VV_PY_GETTER)
VV_PY_MEMBERS(PROPERTIES, VV_PY_SETTER)

#define VV_PY_MEMBER_FUNCTION(name, id, tag, label, doc) VV_PY_FUNCTION(name, id, label, doc)
VV_PY_MEMBERS(STATICS, VV_PY_MEMBER_FUNCTION)
VV_PY_MEMBERS(INSTANCE_METHODS, VV_PY_MEMBER_FUNCTION)
typedef struct {
    uint64_t tag;
    PyMethodDef get, set;
    PyObject *(*wrap)(PyObject *);
} attribute;
#define VV_PY_READ_ONLY(name, id, tag, label, doc) \
    {tag, {label, get_##name, METH_NOARGS, doc}, {0}},
#define VV_PY_PROPERTY(name, id, tag, label, doc) \
    {tag, {label, get_##name, METH_NOARGS, doc}, {label, set_##name, METH_O, doc}},
#define VV_PY_STATIC_ATTRIBUTE(name, id, tag, label, doc) \
    {tag, VV_PY_DESCRIPTOR(name, id, label, doc) {0}, PyStaticMethod_New},
#define VV_PY_INSTANCE_ATTRIBUTE(name, id, tag, label, doc) \
    {tag, VV_PY_DESCRIPTOR(name, id, label, doc) {0}, PyInstanceMethod_New},
static attribute attributes[] = {
    VV_PY_MEMBERS(READ_ONLY, VV_PY_READ_ONLY)
    VV_PY_MEMBERS(PROPERTIES, VV_PY_PROPERTY)
    VV_PY_MEMBERS(STATICS, VV_PY_STATIC_ATTRIBUTE)
    VV_PY_MEMBERS(INSTANCE_METHODS, VV_PY_INSTANCE_ATTRIBUTE)
    {0}
};

// Use ordinary Python properties for reads and writes. The method
// descriptor validates the receiver even for an explicit fget/fset call.
static PyObject *make_attribute(PyTypeObject *type, attribute *a) {
    if (a->wrap) {
        PyObject *module = PyType_GetModule(type);
        PyObject *name = module ? PyModule_GetNameObject(module) : NULL;
        if (!name) return NULL;
        PyObject *func = PyCFunction_NewEx(&a->get, (PyObject *)type, name);
        Py_DECREF(name);
        if (!func) return NULL;
        PyObject *desc = a->wrap(func);
        Py_DECREF(func);
        return desc;
    }
    PyObject *get = PyDescr_NewMethod(type, &a->get);
    if (!get) return NULL;
    PyObject *set = a->set.ml_name ? PyDescr_NewMethod(type, &a->set) : Py_NewRef(Py_None);
    PyObject *desc = set ? PyObject_CallFunction((PyObject *)&PyProperty_Type, "OOOs", get, set, Py_None, a->get.ml_doc)
                         : NULL;
    Py_XDECREF(set);
    Py_DECREF(get);
    return desc;
}

static int add_attributes(registry *table) {
    for (attribute *a = attributes; a->get.ml_name; ++a) {
        PyObject *type = table->items[a->tag];
        PyObject *value = make_attribute((PyTypeObject *)type, a);
        if (!value) return -1;
        int rc = PyObject_SetAttrString(type, a->get.ml_name, value);
        Py_DECREF(value);
        if (rc < 0) return -1;
    }
    return 0;
}

// A projection receives the exact ready resident of the declared family.
#define VV_PY_PROJECT(name, tag, owner) \
    case tag: { \
        const vv_slot_state *state = vive_cpython_borrow(object, owner); \
        return state && vive_##name(state, value); \
    }
bool vive_cpython_project(PyObject *object, uint64_t projection, uint64_t *value) {
    switch (projection) {
        VV_PY_MEMBERS(PROJECTIONS, VV_PY_PROJECT)
        default: return false;
    }
}

typedef bool (*build_store)(vv_slot_state *, uint64_t);

// Complete the independent store before creating the Python wrapper.
// A failed builder releases its partial payload; the input is borrowed.
static PyObject *build(PyObject *context, const family *owner, build_store init, uint64_t value) {
    PyTypeObject *type = registered_type(context, owner);
    if (!type) { refused(); return NULL; }
    Py_INCREF(type);
    store built = {.base = owner};
    PyObject *self = init(&built.state, value) ? allocate(type, NULL, NULL) : NULL;
    if (!self) {
        clear(&built, type);
        refused();
    } else {
        built.phase = ready;
        ((instance *)self)->first = built;
    }
    Py_DECREF(type);
    return self;
}

#define VV_PY_BUILD(name, tag, owner) \
    case tag: return build(context, &families[owner], vive_##name, value);

PyObject *vive_cpython_make(PyObject *context, uint64_t factory, uint64_t value) {
    switch (factory) {
        VV_PY_MEMBERS(FACTORIES, VV_PY_BUILD)
        default: refused(); return NULL;
    }
}

// Python can give a subclass both a parent and its native child
// as separate bases. Visit the child first when lending their stores.
static void include_family(layout *dst, const family *base) {
    const family **p = dst->bases, **before = NULL;
    for (; *p; p++) {
        if (*p == base) return;
        if (!before && is_family(base, *p)) before = p;
    }
    if (before) {
        memmove(before + 1, before, (size_t)(p - before) * sizeof(*p));
        p = before;
    }
    *p = base;
}

// Shared ancestors in an inheritance diamond need one visit, irrespective
// of any Python equality or hashing methods on their metaclasses.
static int collect_bases(PyObject *queue, PyTypeObject *type) {
    PyObject *bases = Py_NewRef(type->tp_bases);
    int result = 0;
    for (Py_ssize_t i = 0; i < PyTuple_GET_SIZE(bases); i++) {
        PyObject *base = PyTuple_GET_ITEM(bases, i);
        Py_ssize_t j = 0, end = PyList_GET_SIZE(queue);
        while (j < end && PyList_GET_ITEM(queue, j) != base) j++;
        if (j == end && (result = PyList_Append(queue, base)) < 0) break;
    }
    Py_DECREF(bases);
    return result;
}

// Visit bases breadth-first, reusing materialized parent layouts.
static layout *class_layout(PyTypeObject *type, PyTypeObject *meta) {
    layout *dst = PyObject_GetTypeData((PyObject *)type, meta);
    if (dst->bases[0]) return dst;
    layout found = {0};
    PyObject *queue = PyList_New(0);
    if (!queue) return NULL;
    if (PyList_Append(queue, (PyObject *)type) < 0) { Py_DECREF(queue); return NULL; }
    for (Py_ssize_t i = 0; i < PyList_GET_SIZE(queue); i++) {
        PyObject *item = PyList_GET_ITEM(queue, i);
        if (!PyObject_TypeCheck(item, meta)) continue;
        PyTypeObject *parent = (PyTypeObject *)item;
        layout *prior = PyObject_GetTypeData(item, meta);
        if (prior->bases[0]) {
            for (unsigned j = 0; prior->bases[j]; j++) include_family(&found, prior->bases[j]);
            continue;
        }
        if (collect_bases(queue, parent) < 0) {
            Py_DECREF(queue);
            return NULL;
        }
    }
    Py_DECREF(queue);
    *dst = found;
    return dst;
}

static PyObject *allocate(PyTypeObject *type, PyObject *args, PyObject *kw) {
    PyTypeObject *meta = metaclass(type);
    if (!meta || !PyObject_TypeCheck((PyObject *)type, meta)) { refused(); return NULL; }
    layout *order = class_layout(type, meta);
    if (!order) return NULL;
    store *rest = NULL;
    if (order->bases[1]) {
        size_t n = 2;
        while (order->bases[n]) n++;
        rest = PyMem_Calloc(n, sizeof(*rest));
        if (!rest) return PyErr_NoMemory();
        for (size_t i = 1; i < n; i++) rest[i - 1].base = order->bases[i];
    }
    instance *object = (instance *)PyType_GenericNew(type, args, kw);
    if (!object) { PyMem_Free(rest); return NULL; }
    object->first.base = order->bases[0];
    object->rest = rest;
    return (PyObject *)object;
}

// A public type may have been renamed since registration.
static const char *family_name(PyTypeObject *type, const family *missing) {
    PyTypeObject *meta = metaclass(type);
    if (!meta) return missing->spec->name;
    for (Py_ssize_t i = 0; i < PyTuple_GET_SIZE(type->tp_mro); i++) {
        PyObject *base = PyTuple_GET_ITEM(type->tp_mro, i);
        PyTypeObject *parent = (PyTypeObject *)base;
        if (parent->tp_dealloc != destroy || !PyObject_TypeCheck(base, meta)) continue;
        layout *decl = PyObject_GetTypeData(base, meta);
        if (decl->bases[0] == missing) return parent->tp_name;
    }
    return missing->spec->name;
}

static PyObject *call_type(PyObject *cls, PyObject *args, PyObject *kw) {
    PyObject *object = PyType_Type.tp_call(cls, args, kw);
    if (!object || !PyObject_TypeCheck(object, (PyTypeObject *)cls)) return object;
    if (Py_TYPE(object)->tp_dealloc != destroy && !metaclass(Py_TYPE(object))) return object;
    instance *value = (instance *)object;
    VV_EACH_STORE(value, s) {
        if (s->phase != ready && !ready_store(object, s->base)) {
            PyErr_Format(PyExc_TypeError, "%s.__init__() must be called when overriding __init__",
                         family_name(Py_TYPE(object), s->base));
            Py_DECREF(object);
            return NULL;
        }
    }
    return object;
}

// Class lookup must return the descriptor itself so assigning Class.method
// to another class attribute keeps its receiver binding.
#if VV_PY_HAS(INSTANCE_METHODS)
static PyObject *class_attribute(PyObject *cls, PyObject *name) {
    PyObject *value = PyType_Type.tp_getattro(cls, name);
    if (!value || !PyCFunction_Check(value)) return value;
    PyObject *mro = Py_NewRef(((PyTypeObject *)cls)->tp_mro);
    for (Py_ssize_t i = 0; i < PyTuple_GET_SIZE(mro); i++) {
        PyObject *dict = PyType_GetDict((PyTypeObject *)PyTuple_GET_ITEM(mro, i));
        PyObject *item = PyDict_GetItemWithError(dict, name);
        if (item && PyInstanceMethod_Check(item) && PyInstanceMethod_GET_FUNCTION(item) == value)
            Py_SETREF(value, Py_NewRef(item));
        Py_DECREF(dict);
        if (PyErr_Occurred()) { Py_CLEAR(value); break; }
        if (item) break;
    }
    Py_DECREF(mro);
    return value;
}
#define VV_PY_CLASS_LOOKUP {Py_tp_getattro, class_attribute},
#else
#define VV_PY_CLASS_LOOKUP
#endif
static int publish_types(PyObject *module) {
    PyType_Slot slots[] = {VV_PY_CLASS_LOOKUP {Py_tp_call, call_type}, {0, NULL}};
    PyType_Spec spec = {VIVE_PY_MODULE(VV_PY_PATH) ".Type", -(int)sizeof(layout), 0,
                        Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE, slots};
    PyObject *meta = PyType_FromSpecWithBases(&spec, (PyObject *)&PyType_Type);
    if (!meta) return -1;
    PyType_Slot shared[] = {{Py_tp_new, allocate}, {Py_tp_dealloc, destroy},
                            {Py_tp_members, offsets}, {0, NULL}};
    PyType_Spec shape = {VIVE_PY_MODULE(VV_PY_PATH) ".Instance", sizeof(instance), 0,
                         Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE | Py_TPFLAGS_IMMUTABLETYPE, shared};
    PyObject *base = PyType_FromMetaclass((PyTypeObject *)meta, module, &shape, NULL);
    Py_DECREF(meta);
    if (!base) return -1;
    for (size_t i = 0; i < family_count; i++) {
        if (publish_type(base, module, &families[i]) < 0) {
            Py_DECREF(base);
            return -1;
        }
    }
    Py_DECREF(base);
    return add_attributes(PyModule_GetState(module));
}
#endif

#ifndef VIVE_PY_ATTACH
static int publish(PyObject *module) {
    (void)module;
#if VV_PY_HAS(TYPES)
    if (publish_types(module) < 0) return -1;
#endif
#if VV_PY_HAS(TYPES) || VV_PY_HAS(GLOBALS)
    ((registry *)PyModule_GetState(module))->active = true;
#endif
    return 0;
}
#endif

VV_PY_MEMBERS(FUNCTIONS, VV_PY_FUNCTION)
static PyMethodDef functions[] = {VV_PY_MEMBERS(FUNCTIONS, VV_PY_DESCRIPTOR) {0}};
#ifdef VIVE_PY_ATTACH
#define VV_PY_MODULE(name, tag, path, doc) \
    int vive_cpython_register_##name(PyObject *module) { \
        return PyModule_AddFunctions(module, functions); \
    }
#else
#define VV_PY_MODULE(name, tag, path, doc) \
    static int run(PyObject *module) { \
        if (publish(module) < 0) return -1; \
        return vive_##name##_exec(handle(module)) ? 0 : refused(); \
    } \
    static PyModuleDef_Slot slots[] = {{Py_mod_exec, run}, {0, NULL}}; \
    static struct PyModuleDef module_spec = {PyModuleDef_HEAD_INIT, path, sizeof(doc) > 1 ? doc : NULL, VV_MODULE_SIZE, functions, slots, VV_MODULE_HOOKS}; \
    PyMODINIT_FUNC PyInit_##name(void) { return PyModuleDef_Init(&module_spec); }

#endif
VIVE_PY_MODULE(VV_PY_MODULE)
