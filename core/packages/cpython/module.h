// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Compile once as C beside the generated package workers.
#include <Python.h>
#include <structmember.h>
#include "package.h"
#include "vive_core.h"

static inline uint64_t handle(PyObject *object) {
    return (uintptr_t)object;
}

// A checked export can refuse without setting a Python exception.
static int refused(void) {
    if (!PyErr_Occurred())
        PyErr_SetString(PyExc_RuntimeError, "Vive call refused");
    return -1;
}

#define VV_PY_FUNCTION(name, tag, label, doc) \
    static PyObject *method_##name(PyObject *self, PyObject *args, PyObject *kw) { \
        uint64_t result; \
        if (vive_##name(handle(self), handle(args), handle(kw), &result)) \
            return (PyObject *)(uintptr_t)result; \
        refused(); \
        return NULL; \
    }
#define VV_PY_DESCRIPTOR(name, tag, label, doc) \
    {label, (PyCFunction)(void (*)(void))method_##name, METH_VARARGS | METH_KEYWORDS, doc},

#ifdef VIVE_CODES_PY_TYPES
typedef struct {
    PyObject_HEAD
    vv_slot_state state;
    PyObject *weakrefs;
    enum { empty, busy, ready } phase;
} instance;

typedef bool (*initialize)(vv_slot_state *, uint64_t, uint64_t, uint64_t);
typedef bool (*cleanup)(vv_slot_state *);

static void clear(instance *object, cleanup close) {
    PyObject *type, *value, *trace;
    // Resident finalizers can call Python. Preserve the original exception.
    PyErr_Fetch(&type, &value, &trace);
    object->phase = busy;
    if (!object->state.failed && !close(&object->state)) {
        refused();
        PyErr_WriteUnraisable((PyObject *)Py_TYPE(object));
    }
    vv_slot_state_dispose(&object->state);
    object->phase = empty;
    PyErr_Restore(type, value, trace);
}

static int construct(PyObject *self, PyObject *args, PyObject *kw,
                     initialize init, cleanup close) {
    instance *object = (instance *)self;
    // Reinitialization must not replace a live store, even from a callback.
    if (object->phase == ready) return 0;
    if (object->phase == busy) return refused();
    object->phase = busy;
    if (init(&object->state, handle(self), handle(args), handle(kw))) {
        object->phase = ready;
        return 0;
    }
    clear(object, close);
    return refused();
}

static void destroy(PyObject *self, cleanup close) {
    instance *object = (instance *)self;
    PyTypeObject *type = Py_TYPE(self);
    // CPython weak references cannot revive an instance with zero references.
    if (object->phase == ready) clear(object, close);
    if (object->weakrefs) PyObject_ClearWeakRefs(self);
    type->tp_free(self);
    Py_DECREF(type);
}

#define VV_PY_METHOD(name, tag, label, doc) \
    static PyObject *method_##name(PyObject *self, PyObject *args, PyObject *kw) { \
        instance *object = (instance *)self; \
        uint64_t result; \
        if (object->phase == ready && \
            vive_##name(&object->state, handle(self), handle(args), handle(kw), &result)) \
            return (PyObject *)(uintptr_t)result; \
        refused(); \
        return NULL; \
    }
static PyMemberDef offsets[] = {
    {"__weaklistoffset__", T_PYSSIZET, offsetof(instance, weakrefs), READONLY, NULL}, {0}
};

static int publish_type(PyObject *meta, PyObject *module, const char *label,
                        PyType_Spec *spec, PyMethodDef *methods) {
    PyObject *type = PyType_FromMetaclass((PyTypeObject *)meta, module, spec, NULL);
    if (!type) return -1;
    // Installing the descriptor through the type populates its special method slot.
    for (PyMethodDef *m = methods; m->ml_name; ++m) {
        PyObject *desc = PyDescr_NewMethod((PyTypeObject *)type, m);
        if (!desc || PyObject_SetAttrString(type, m->ml_name, desc) < 0) {
            Py_XDECREF(desc);
            Py_DECREF(type);
            return -1;
        }
        Py_DECREF(desc);
    }
    int status = PyModule_AddObjectRef(module, label, type);
    Py_DECREF(type);
    return status;
}

#define VV_PY_PATH(name, tag, path, doc) path
#define VV_PY_TYPE(key, tag, label, doc, init_doc) \
    VIVE_CODES_##key##_METHODS(VV_PY_METHOD) \
    static PyObject *method_##key##_init(PyObject *self, PyObject *args, PyObject *kw) { \
        if (construct(self, args, kw, vive_##key##_init, vive_##key##_clear) < 0) return NULL; \
        Py_RETURN_NONE; \
    } \
    static PyMethodDef methods_##key[] = { \
        VV_PY_DESCRIPTOR(key##_init, 0, "__init__", init_doc) \
        VIVE_CODES_##key##_METHODS(VV_PY_DESCRIPTOR) {0}}; \
    static void drop_##key(PyObject *self) { destroy(self, vive_##key##_clear); } \
    static PyType_Slot slots_##key[] = { \
        {Py_tp_new, PyType_GenericNew}, {Py_tp_dealloc, drop_##key}, \
        {Py_tp_doc, sizeof(doc) > 1 ? doc : NULL}, {Py_tp_members, offsets}, {0, NULL} \
    }; \
    static PyType_Spec spec_##key = {VIVE_CODES_PY_MODULE(VV_PY_PATH) "." label, \
        sizeof(instance), 0, Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE, slots_##key};

VIVE_CODES_PY_TYPES(VV_PY_TYPE)

#define VV_PY_OWNER(key, tag, label, doc, init_doc) \
    if (base->tp_dealloc == drop_##key) return base;

// An unrelated class can also use this metaclass. Check the instance layout
// by finding one of our native bases before reading its construction state.
static PyTypeObject *owner_type(PyTypeObject *type) {
    for (PyTypeObject *base = type; base; base = base->tp_base) {
        VIVE_CODES_PY_TYPES(VV_PY_OWNER)
    }
    return NULL;
}

static PyObject *call_type(PyObject *cls, PyObject *args, PyObject *kw) {
    PyObject *object = PyType_Type.tp_call(cls, args, kw);
    if (!object || !PyObject_TypeCheck(object, (PyTypeObject *)cls)) return object;
    PyTypeObject *owner = owner_type(Py_TYPE(object));
    if (owner && ((instance *)object)->phase != ready) {
        PyErr_Format(PyExc_TypeError, "%s.__init__() must be called when overriding __init__", owner->tp_name);
        Py_DECREF(object);
        return NULL;
    }
    return object;
}

#define VV_PY_ADD_TYPE(key, tag, label, doc, init_doc) \
    if (publish_type(meta, module, label, &spec_##key, methods_##key) < 0) { \
        Py_DECREF(meta); \
        return -1; \
    }

static int publish_types(PyObject *module) {
    PyType_Slot slots[] = {{Py_tp_call, call_type}, {0, NULL}};
    PyType_Spec spec = {VIVE_CODES_PY_MODULE(VV_PY_PATH) ".Type", 0, 0,
                        Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE, slots};
    PyObject *meta = PyType_FromSpecWithBases(&spec, (PyObject *)&PyType_Type);
    if (!meta) return -1;
    VIVE_CODES_PY_TYPES(VV_PY_ADD_TYPE)
    Py_DECREF(meta);
    return 0;
}
#else
static int publish_types(PyObject *module) { (void)module; return 0; }
#endif

#ifndef VIVE_CODES_PY_FUNCTIONS
#define VIVE_CODES_PY_FUNCTIONS(ROW)
#endif
VIVE_CODES_PY_FUNCTIONS(VV_PY_FUNCTION)
static PyMethodDef functions[] = {VIVE_CODES_PY_FUNCTIONS(VV_PY_DESCRIPTOR) {0}};
#define VV_PY_MODULE(name, tag, path, doc) \
    static int run(PyObject *module) { \
        if (publish_types(module) < 0) return -1; \
        return vive_##name##_exec(handle(module)) ? 0 : refused(); \
    } \
    static PyModuleDef_Slot slots[] = {{Py_mod_exec, run}, {0, NULL}}; \
    static struct PyModuleDef spec = {PyModuleDef_HEAD_INIT, path, sizeof(doc) > 1 ? doc : NULL, 0, functions, slots, NULL, NULL, NULL}; \
    PyMODINIT_FUNC PyInit_##name(void) { return PyModuleDef_Init(&spec); }

VIVE_CODES_PY_MODULE(VV_PY_MODULE)
