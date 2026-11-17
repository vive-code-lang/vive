config_check_dir := $(dir $(lastword $(MAKEFILE_LIST)))
CHECK_SOURCE := $(abspath $(config_check_dir)config_check.c)
CHECK_OUT := $(dir $(CHECK_LIB))xeve-config-check
CPPFLAGS += $(shell pkg-config --cflags xeve) -I$(config_check_dir)
LDFLAGS += -Wl,-rpath,$(shell pkg-config --variable=libdir xeve)
FF_EXTRALIBS += $(shell pkg-config --libs xeve)
include $(config_check_dir)../service_check.mk

.PHONY: check-xeve-config
check-xeve-config: $(CHECK_OUT)
	$(CHECK_OUT)
