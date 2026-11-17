# Upstream fate-list includes these targets, but make fate does not run them.
.PHONY: fate-vive-hardware-list
fate-vive-hardware-list:
	$(info FATE_HARDWARE $(sort $(FATE_HW-yes)))
	@:
