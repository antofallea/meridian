"""Exact multi-agent epistemic logic (S5n) and strategic game-theoretic truth over RIFT."""

from .epistemic import EpistemicWorld
from .game import StrategicGame, read_game

__all__ = ["EpistemicWorld", "StrategicGame", "read_game"]
