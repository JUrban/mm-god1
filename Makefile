.PHONY: setup units verify build smoke complete checkpoint
setup:
	bash tools/install.sh
units:
	python3 tools/project.py units
verify:
	python3 tools/project.py verify
build:
	python3 tools/project.py build
smoke:
	python3 tools/project.py --project fixtures/smoke build --complete
	python3 tools/smoke.py
complete:
	python3 tools/project.py build --complete
checkpoint:
	bash tools/checkpoint.sh
