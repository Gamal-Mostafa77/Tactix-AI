# AI Tactix — Cyber Defense Simulator

A turn-based game where a **Hacker** and a **Defender** fight over a computer network. Both sides can be played by an AI built on classic search algorithms: **BFS, DFS, Minimax and Alpha-Beta pruning**.

It is a closed, simplified, educational simulation. It never touches a real network.

Course project, AI course, Faculty of Computers and Informatics, Tanta University.

## The idea

The network is a graph. Devices are nodes and connections are links. The Hacker enters at **Start** (the Internet) and tries to reach the **Server** (the target). The Defender isolates one device per turn to cut his routes.

- **Hacker** moves one step per turn toward the Server.
- **Defender** isolates one device per turn, never Start, the Server, or the device the Hacker stands on.
- **Isolation budget:** the Defender can be limited to 1, 2, 3 or 4 isolations, or have no limit.

### The game always ends

Every game ends in one of two ways. There is no timeout and no draw.

1. The Hacker reaches the Server (**Hacker wins**).
2. No open route to the Server is left (**Defender wins**).

Why it is guaranteed: every Defender turn isolates a new device, and isolated devices never come back. If the budget runs out while a route is still open, nothing can stop the Hacker, so he walks in automatically.

## The algorithms

| Algorithm | Used for |
|---|---|
| **BFS** | Shortest distance from the Hacker to the Server. Distance = infinity means every route is cut (Defender wins). Also used to order moves. |
| **DFS** | Counts every attack path and ranks the devices that appear on the most paths (bottleneck analysis). |
| **Minimax** | Chooses the best move for both players, searching to the end of the game. No search depth and no evaluate function: every branch ends in a real win or loss. Faster wins score higher. |
| **Alpha-Beta pruning** | Skips branches that cannot change the decision. In our 100-game runs it cut the search by about 74% (easy), 81% (medium) and 84% (hard), with the same decision every time. |

A memory table stores the value of every position already solved, and moves are ordered so that more branches get pruned.

## Features

- **Three play modes:** AI vs AI, play as the Hacker, play as the Defender.
- **Hint:** ask the AI for a suggested move.
- **Scenarios:** a random network, a bank network (12 devices), and a power plant (7 devices).
- **Difficulty = network size:** easy is about 8 to 9 devices, medium about 10 to 12, hard about 12 to 14. The AI always plays its best.
- **Fair random networks:** before a game starts, the full Minimax search checks that the Defender has a winning strategy.
- **Real device names and risk levels** (Firewall, VPN Gateway, Active Directory, Database, and so on).
- **Alpha-Beta toggle** and live search statistics (nodes visited, branches pruned).
- **Incident report** at the end of each game, mapped to MITRE ATT&CK tactics, with bottleneck analysis. It can be saved to a file.
- **Statistical simulation:** run 20, 50 or 100 AI vs AI games and see charts for win rates and the Alpha-Beta saving.

## Run it

Requirements: **Python 3.8+** with **tkinter** (included with the standard Python installer). No other packages.

```bash
python final.py
```

On Linux, if tkinter is missing: `sudo apt install python3-tk`.

## Sample results (100 games each)

| Isolation budget | Hacker wins | Defender wins |
|---|---|---|
| 1 | 100 | 0 |
| 2 | 12 | 88 |
| 3, 4 or unlimited | 0 | 100 |

Networks here are random medium networks that the Defender can beat with an unlimited budget. With a budget of 2, the Hacker still wins on networks where the Server has 3 incoming links.

Minimum budget that guarantees a Defender win: bank network 3, power plant 2.

## Known limits and ideas

- A simplified model: no real traffic, ports or vulnerabilities.
- One Hacker and one Defender, taking turns, with a fixed cost per isolation.
- Ideas: real network data and incident reports, more attack types and defender tools (patching, monitoring), a smarter AI for very large networks, a web version and multiplayer.

## Team

1. Menna Allah Hossam Farag (Leader) (CS)
2. Gamal Mostafa Mohamed Aboghazla (IT)
3. Ali Ekrami Ali Abdellatif (CS)
4. Abdulhamid Elsayed El Desouky Hamouda (CS)
5. Abdulrahman Ahmed Ragab Abdulmageed (Modric) (CS)
6. Mostafa Abdulfatah Esmail Eissa (CS)
7. Ahmed Khairy Fathy Elgazar (CS)
